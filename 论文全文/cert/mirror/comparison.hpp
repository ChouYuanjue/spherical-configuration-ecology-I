// Chapters 11 and 12: global comparison for a reflection with two or four fixed points.
// C++17, IEEE binary64, nearest rounding. No fast math or FMA contraction.
#include <algorithm>
#include <array>
#include <vector>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <iomanip>
#include <limits>
#ifdef NDEBUG
#error Keep assertions on
#endif
#ifdef __FAST_MATH__
#error Fast math is not allowed
#endif
#include <fstream>
#include <string>
using namespace std;
// Preorder trace. Zero splits a box. One starts a leaf with a height bit
// and two bits for the list of bisections in the exponent.
// No decision is accepted without running the leaf predicate.
enum Mode {Search, Emit, Read};
Mode mode=Search;
vector<unsigned char> input;
ofstream trace;
struct Bits{
 size_t bit=0;
 vector<unsigned char> bytes;
 int next(){
  assert(bit/8<input.size());
  unsigned char x=input[bit/8];
  int val=(x>>(bit%8))&1;
  bit++;return val;
 }
 void add(int b){
   if(bit%8==0)bytes.push_back(0);
   bytes.back()|=b<<(bit%8);++bit;
 }
 void pad(){while(bit%8!=0)assert(!next());}
};
thread_local Bits work;
thread_local int proposal=0,policy=0;
using Mask=unsigned long long;
thread_local Mask used=0;
extern const Mask hints[4];
int choosePolicy(){
 int best=0;
 for(int i=1;i<4;i++)
   if((used & hints[i])==hints[i] &&
       __builtin_popcountll(hints[i])>__builtin_popcountll(hints[best]))best=i;
 return best;
}
size_t pos=0;
thread_local long long trials=0;
// Each subtree has its own final zero padding so workers need no header.
void emit(const Bits& t){if(t.bytes.size()) trace.write((const char*)t.bytes.data(),t.bytes.size());}
size_t skip(Bits &t){
 size_t left=1;
 while(left){
   if(t.next()){t.next();t.next();t.next();--left;}else ++left;
 }
 t.pad();return t.bit;
}
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
constexpr double guard62=2.e-9; // additive enclosure on edge and normalized moment formulas
constexpr double margin=5.e-9;
constexpr int N=8;

using B=array<double,7>;
double sq(double x){return x*x;}
double powi(double x,int k){double r=1.;while(k){if(k&1)r*=x;k>>=1;if(k)x=x*x;}return r;}

#ifdef FOUR_FIXED
const int w[]={1,1,1,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1};
constexpr int lowGrid=17;
#else
const int w[]={1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2};
constexpr int lowGrid=0;
#endif
constexpr int edges=sizeof(w)/sizeof(w[0]);
thread_local long long nodes=0,cnt[120]={};thread_local int dep=0;
double ht_[70],Yroot[70][65];
double tab[70][65][65];
void pre(){
 assert(fegetround()==FE_TONEAREST);
 for(int j=0;j<=69;j++){
   double h=ht_[j]=j==69?1./3:(265+j)/1000.;
   for(int n=4;n<=64;n++){
     double a=.75*(1+h),b=1.5*h;
     double c=.75*(1-h)*(1+1/sqrt(2.)),d=.75*(1-h)*(1-1/sqrt(2.));
     double y=8*(powi(a,n)+powi(c,n)+powi(d,n))+4*powi(b,n)+1.e-10;
     assert(y>0.3 && y<16.);
     double v=Yroot[j][n]=pow(y,1./n)*(4./3)+1.e-10;
     assert(v>1. && v<3. && powi(.75*v,n)>y+1.e-11);
     for(int a=5;a<=n;a++){
        double z=pow(y/powi(.75*(1+h),n),1./a)+1e-10;
        assert(z>1&&z<2&&powi(z,a)*powi(.75*(1+h),n)>y+1e-11);
        tab[j][a][n]=z*(1+h);
     }
   }
 }
}

struct affine{
 double b,v[8];
 void acc(const affine&A,double m=1){
   b+=m*A.b;for(int j=0;j<N;j++)v[j]+=m*A.v[j];
 }
 double eval(const double*x)const{double s=b;for(int i=0;i<N;i++)s+=v[i]*x[i];return s;}
 double size()const{double s=abs(b);for(double z:v)s+=abs(z);return s;}
 double minv()const{double s=b;for(int i=0;i<N;i++)s+=min(0.,v[i]);return s;}
 double maxv()const{double s=b;for(int i=0;i<N;i++)s+=max(0.,v[i]);return s;}
};
affine make(double base,B g,B r,double er=0){affine f{}; f.b=base-er;for(int j=0;j<7;j++){f.b-=g[j]*r[j];f.v[j]=2*g[j]*r[j];}return f;}
// variables x in [0,1] plus constraints b+vx<=0
struct LP{
 affine a[128],orig[128];
 int basic[128],cols[8],n,sw;
 double x[8];
 void init(){
   n=0;sw=0;
   for(int i=0;i<N;i++){a[i]={};a[i].b=1.;a[i].v[i]=-1.;cols[i]=i;basic[i]=i+N;x[i]=0;}
   n=N;
 }
 int add(affine o){
    assert(abs(o.b)<8192); for(double u:o.v)assert(abs(u)<8192);
    double e=o.minv();if(e>1e-8)return -1;
    assert(n<128);orig[n]=o;
    affine f{};f.b=-o.b;
    for(int j=0;j<N;j++)if(cols[j]<N)f.v[j]=-o.v[cols[j]];
    for(int i=0;i<n;i++)if(basic[i]<N)f.acc(a[i],-o.v[basic[i]]);
    basic[n]=n+N;a[n++]=f;
    int k=n-1;
    while(a[k].b< -1.e-10){
       if(++sw>180)return 1;
       int j=-1;
       for(int i=0;i<N;i++)if(a[k].v[i]>1.e-11&&(j<0||a[k].v[i]>a[k].v[j]))j=i;
       if(j==-1){
           affine comb{};double scale=1.;
           if(basic[k]>=2*N)comb.acc(orig[basic[k]-N]);
           for(int i=0;i<N;i++)if(cols[i]>=2*N&&a[k].v[i]<0){ double mult=-a[k].v[i];if(!(mult<1.e12))return 1;
              scale+=mult;comb.acc(orig[cols[i]-N],mult);}
           if(comb.minv()>1.e-8*scale)return -1;
           return 1;
       }
       int u=k; // pivot
       affine b=a[u];double d=-1./b.v[j];b.v[j]=-1.;
       for(double &z:b.v) z*=d; b.b*=d;
       for(int i=0;i<n;i++)if(i!=u){
         double v=a[i].v[j];a[i].v[j]=0.;a[i].acc(b,v);
       }
       a[u]=b;swap(cols[j],basic[u]);
       k=0;for(int i=1;i<n;i++)if(a[i].b<a[k].b)k=i;
    }
    fill(x,x+N,0.);
    for(int i=0;i<n;i++)if(basic[i]<N)x[basic[i]]=clamp(a[i].b,0.,1.);
    return 0;
 }
};
thread_local long long nLP=0,nIt=0;
struct Data{
 affine ed[edges],mom[5];
 double er[5];
 bool cube=false;
 // Upper support for 1/3 minus the norm of the moment vector.
 affine ht(const double*x){
    affine ans{};ans.b=1./3+margin;
    double ps[5],norm=1e-25;
    for(int i=0;i<5;i++){
       double m=mom[i].eval(x);ps[i]=copysign(max(0.,abs(m)-er[i]),m);norm+=ps[i]*ps[i];}
    norm=sqrt(norm)*(1.+1.e-10);
    double sum=0;
    for(int i=0;i<5;i++){double v=ps[i]/norm;sum+=v*v;ans.acc(mom[i],-v);ans.b+=er[i]*abs(v);}
    assert(sum<1.-1.e-11);
    return ans;
 }
 // One convex projection for a single power, a band or the infinite tail.
 // b=0 denotes infinity. Trial points do not enter the proof.
 bool band(int a,int b,int il,int ih,const affine& L){
    LP z;z.init();nLP++;
    for(int i=0;i<N;i++)z.x[i]=.5;
    const double vl=ht_[il],vh=ht_[ih];
    for(int k=0;k<(!b?40:(a==b?16:10));k++){
       nIt++;
       double t[edges],T=-1;
       double l=vl,h=vh;
       double k0=b?double(a)/b:0;
       double alpha=1+(k0-1)*z.x[7];
       double H=clamp(L.eval(z.x),vl,vh);
       if(!b && lowGrid==0)alpha=max(alpha,0.0625);
       if(!b && lowGrid==17){
          double peak=0;for(int i=0;i<edges;i++)peak=max(peak,ed[i].eval(z.x)-H);
          alpha=max(alpha,8*peak/(1+H));
       }
       for(int i=0;i<edges;i++){t[i]=ed[i].eval(z.x)-H+alpha*(1+H);T=max(T,t[i]);}
       if(!(T>=1e-9))return false;
       double sum=0,ld=0;affine cut{};
       for(int i=0;i<edges;i++)if(t[i]>0){
          double s=t[i]/T;assert(s>=0&&s<=1.);
          double y=powi(s,a-1)*w[i];
          sum+=y;ld+=y*s;cut.acc(ed[i],y);
       }
       double beta=pow(ld,1.-1./a)+1.e-10;
       assert(beta>1.&&beta<30.&&powi(beta,a)>powi(ld+1.e-11,a-1)*(1.+1.e-11));
       double lo[2],hi[2];
       lo[0]=beta*Yroot[il][a]-sum; hi[0]=beta*Yroot[ih][a]-sum;
       // At b=infinity alpha=0. Column 0 of tab is identically zero.
       lo[1]=beta*k0*tab[il][a][b]+sum*(vl-k0*(1+vl));
       hi[1]=beta*k0*tab[ih][a][b]+sum*(vh-k0*(1+vh));
       if(a==b){lo[1]=lo[0];hi[1]=hi[0];}
       if(il==ih) {cut.b-=lo[0];cut.v[7]=lo[0]-lo[1];}
       else{
          // Use the same slope at both ends of the reciprocal-power interval.
          double sl=(hi[0]-lo[0])/(h-l),sh=(hi[1]-lo[1])/(h-l);
          double slope=(1-z.x[7])*sl+z.x[7]*sh;
          if(cube)slope=0.;
          assert(abs(slope)<240.);
          if(il==lowGrid&&slope>0)slope*= (h-l)/(h-min(l,L.minv()-1e-9));
          double c=max(-slope,0.)*max(0.,L.maxv()-h+1.e-10);
          if(il==lowGrid&&slope>0)l=min(l,L.minv()-1e-9);
          assert(abs(slope)<240. && l>=-21.);
          double al=max(lo[0]-slope*l,hi[0]-slope*h);
          double ah=max(lo[1]-slope*l,hi[1]-slope*h);
          cut.b-=al+c;
          cut.v[7]=al-ah;
          cut.acc(L,-slope);
       }
       cut.b-=1.e-8;
       if(!(cut.eval(z.x)>1.e-10))return false;
       int u=z.add(cut);if(u)return u<0;
    }
    return false;
 }
 bool span(int a,int b,int jl,int jh,const affine &z0){
   
   if(a==b)return band(a,b,jl,jh,z0);
   int m=(a+b)/2;assert(6<=m&&m<=62);
   Mask cut=1ull<<(m-6);
   if((mode!=Read||!(hints[policy]&cut)) && band(a,b,jl,jh,z0))return true;
   used|=cut;
   return span(a,m,jl,jh,z0)&&span(m+1,b,jl,jh,z0);
 }

};

int compare(Data&dc,const B& r,double scale){
 double xc[8]={.5,.5,.5,.5,.5,.5,.5,.5};
 affine z0=dc.ht(xc); if(z0.size()>20)return -8;
 double rr=0;
 for(int i=0;i<7;i++)rr+=r[i]*r[i];
 for(int t=(mode==Read?proposal:0);t<2;t++){
 if(mode==Read && t!=proposal)break;
 if(t==1) z0.b+=min(.055,rr*scale);
 assert(z0.size()<20.1);
 int j0=clamp(int(floor((z0.minv()-.265-guard62)*1000)),lowGrid,60);
 int j1=clamp(int(ceil((z0.maxv()-.265+guard62)*1000)),lowGrid,69);
 if(dc.cube){j0=17;j1=69;}
 assert(j1>=j0);
 used=0;
 if(!dc.cube&&!dc.band(64,0,j0,j1,z0))return -2;
 if(!dc.span(5,5,j0,j1,z0))continue;
 if(!dc.span(6,8,j0,j1,z0))return -6;
 if(!dc.span(9,14,j0,j1,z0))return -9;
 if(!dc.span(15,24,j0,j1,z0))return -15;
 if(!dc.span(25,63,j0,j1,z0))return -25;
 proposal=t;trials+=t;return 5;
}
return -5;
}
