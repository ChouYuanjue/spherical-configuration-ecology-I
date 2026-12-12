#include <array>
#include <cmath>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <iomanip>
#include <vector>
#include <limits>
#include <cstdlib>
#include <cfenv>
#ifdef __FAST_MATH__
#error Compile without fast-math
#endif
#ifdef NDEBUG
#error Keep assertions enabled
#endif
static_assert(std::numeric_limits<double>::is_iec559&&std::numeric_limits<double>::digits==53);
using namespace std;
constexpr int G=7;
double sq(double a){return a*a;}
using V=array<double,G>;
constexpr double eps=0x1p-41;
// c + grad . z + [-r,r], abs(z_i) <= 1, z_i shared over a box.
struct F {
 double v,r; V g;
 F(double a=0):v(a),r(0),g{}{}
 double dl()const{double d=0;for(double a:g)d+=abs(a);return d;}
 double dr()const{return (dl()+r)*(1+eps)+eps;}
 double lo()const{return v-dr()-eps*(1+abs(v));}
 double hi()const{return v+dr()+eps*(1+abs(v));}
 double av()const{return abs(v)+dr()+eps*(1+abs(v));}
};
F operator+(const F& a,const F& b){
 F s(a.v+b.v); for(int i=0;i<G;++i)s.g[i]=a.g[i]+b.g[i];
 s.r=a.r+b.r+eps*(1+a.av()+b.av());return s;
}
F operator-(F a){a.v=-a.v;for(double& u:a.g)u=-u;return a;}
F operator-(const F& a,const F& b){return a+(-b);}
F operator*(const F& a,const F& b){
 F s(a.v*b.v);for(int i=0;i<G;++i)s.g[i]=a.v*b.g[i]+a.g[i]*b.v;
 auto p=a.dr(),q=b.dr();s.r=p*q+abs(a.v)*b.r+abs(b.v)*a.r+eps*(1+a.av()*b.av());return s;
}
F operator*(double a,F b){
 b.r=abs(a)*b.r+eps*(1+abs(a)*b.av());
 b.v*=a;for(double& u:b.g)u*=a;return b;
}
F inv(const F& a){
 assert(a.lo()>.1);F s(1/a.v);
 double t=s.v*s.v; for(int i=0;i<G;++i)s.g[i]=-t*a.g[i];
 s.r=t*(a.r+a.dr()*a.dr()/a.lo())+eps*(1+t*a.av()+s.v+t*a.dr()*a.dr()/a.lo());
 return s;
}
F root(const F& a){
 assert(a.lo()>.1);F s(sqrt(a.v)); double t=.5/s.v;
 for(int i=0;i<G;++i)s.g[i]=t*a.g[i];
 double h=a.dr()/(s.v+sqrt(a.lo()));
 s.r=t*(a.r+h*h)+eps*(1+t*a.av()+s.v+t*h*h);
 return s;
}
F sq(const F& a){return a*a;}
// (h^2,2hk,k^2,2hd,2kd,d^2, B,C,M) coefficients.
struct Q{
 F t[9];
 F& operator[](int j){return t[j];}const F& operator[](int j)const{return t[j];}
};
Q operator+(Q a,const Q& b){for(int i=0;i<9;++i)a[i]=a[i]+b[i];return a;}
Q operator-(Q a,const Q& b){for(int i=0;i<9;++i)a[i]=a[i]-b[i];return a;}
Q operator-(Q a){for(auto& q:a.t)q=-q;return a;}
Q operator*(const F& b,Q a){for(auto& q:a.t)q=b*q;return a;}
Q operator*(double b,Q a){for(auto& q:a.t)q=b*q;return a;}
Q sq(F a,F b,F c){return {a*a,a*b,b*b,a*c,b*c,c*c};}
Q H2=sq(1,0,0),K2=sq(0,1,0),D2=sq(0,0,1),HK={0,1,0,0,0,0},I={1,0,1,0,0,1};
struct Box{
 V t,r;
 F get(int j)const{F a(t[j]);a.g[j]=r[j];return a;}
 void dump()const{
  for(double d:t)cerr<<d<<" ";
  cerr<<" +- ";
  for(double d:r)cerr<<d<<" ";cerr<<"\n";
 }
};

static_assert(ntest==23||ntest==28);
// Edge groups in the order used in the proof. t is the average, w the half-difference.
struct Geo {
 F c,a,b,m,h,k,d,ca,aa,ba,ma,s,r,u,de,im,du,dv,g,z,J;
 Q J2,de2;
 F t[10],w[10];
 double low[10],high[10],wa[10];
 Q W[10];
 Geo(const Box& o,bool lowRange=false) {
  F d0;
  if(!lowRange){
  b=o.get(0);F x=o.get(1),y=o.get(2);c=b+y+x;a=b+y-x;m=root(.5*(1-b*b))+o.get(3);
  h=o.get(4);k=o.get(5);d0=o.get(6);d=(d0-m*k)*inv(b);
  }else{
  c=o.get(0);a=o.get(1);b=o.get(2);m=o.get(3);
  h=o.get(4);k=o.get(5);d=o.get(6);d0=b*d+m*k;
  }
  ca=c*c;aa=a*a;ba=b*b;ma=m*m;
  s=root(1-ca);r=root(1-aa-h*h);
  F u2=1-ba-ma-d*d-k*k;
  u=.5*(root(u2+2*d0)+root(u2-2*d0));
  F v=inv(u);de=d0*v;im=inv(u*u-de*de);du=m*v;dv=b*v;
  J=a*h+2*b*k+2*m*d;
  g=ca+2*aa+4*ba+2*ma-3+h*h+4*d*d+2*k*k;
  z=aa-ca+2*ba+4*ma-2+2*h*h+2*d*d+4*k*k;
  J2=sq(a,2*b,2*m);de2=sq(0,du,dv);
  t[0]=c*a;w[0]=s*h;W[0]=sq(s,0,0);
  t[1]=1-2*u2;w[1]=4*d0;W[1]=sq(0,4*m,4*b);
  t[2]=1-2*(ma+d*d+de*de);
  t[3]=-b*c+m*s;w[3]=c*d-s*k;W[3]=sq(0,-s,c);
  t[4]=-a*b-h*k+r*u;w[4]=a*d+m*h+r*de;W[4]=sq(m,r*du,a+r*dv);
  t[5]=2*ca-1;
  t[6]=2*(aa+h*h)-1;
  t[7]=2*(ba+k*k+de*de)-1;
  t[8]=-b*c-m*s;w[8]=c*d+s*k;W[8]=sq(0,s,c);
  t[9]=-a*b-h*k-r*u;w[9]=a*d+m*h-r*de;W[9]=sq(m,-r*du,a-r*dv);
  for(int i=0;i<10;++i){
   low[i]=1+t[i].lo()-eps;high[i]=1+t[i].hi()+eps;wa[i]=w[i].av();
  }
 }
 bool feasible(double T) {
  for(int i=0;i<5;++i){
   if(t[i].lo()>T||(t[i]+w[i]).lo()>T||(t[i]-w[i]).lo()>T)return false;
   wa[i]=min(wa[i],1+T-low[i]+eps);
  }
  return true;
 }
};
constexpr int mult[10]={4,2,2,4,4,1,1,2,4,4};
double power(double x,int n) {
 double y=1;
 for(;n;n>>=1,x*=x)if(n&1)y*=x;
 return y;
}
double slope(double t,double w,int n) {
 double a=0;
 for(int j=0;j<n;++j)a=(1+t*a)/(t+w*w*a);
 return a*(1-1e-10);
}

// Build the common system for n=1, the infinite tail, and 2<=n<ntest.
int good(const Geo& o,Q *sys) {
 for(int j=0;j<5;++j)
  if(!(o.low[j]>.6 && o.high[j]<2.0 && o.wa[j]>=0 && o.wa[j]<.2))return 0;
 Q B,C,M; B[6]=1;C[7]=1;M[8]=1;
 int num=0;
 const auto &a=o.a,&b=o.b,&c=o.c,&s=o.s,&m=o.m,&r=o.r,&u=o.u,&de=o.de;
 const auto &h=o.h,&k=o.k,&d=o.d;
 Q A=2*B-C;
 Q H1=sq(1,-2,0)+o.J2+o.g*((c-a)*C+2*(a+b)*B+2*D2)+o.z*(2*m*M-c*C+H2+2*K2)+o.J*(h*A+2*k*B+2*d*M);
 sys[num++]=H1;
 Q L[10],D[10];
 Q G=b*B+m*M+D2+K2,F1=d*B+k*M;
 Q U=-o.im*(u*(G+o.de2)+de*F1),P=o.im*(de*(G+o.de2)+u*F1);
 Q S=-(c*inv(s))*C,R=-inv(r)*(a*A+H2);
 L[0]=c*A+a*C;D[0]=h*S;
 L[1]=4*G;D[1]=4*F1;
 L[2]=-4*(m*M+D2+o.de2+de*P);
 L[3]=-b*C-c*B+m*S+s*M;D[3]=d*C-k*S;
 L[4]=-b*A-a*B-HK+r*U+u*R;D[4]=d*A+h*M+r*P+de*R;
 L[5]=4*c*C;L[6]=4*(a*A+H2);L[7]=4*(b*B+K2+o.de2+de*P);
 L[8]=-b*C-c*B-m*S-s*M;D[8]=d*C+k*S;
 L[9]=-b*A-a*B-HK-r*U-u*R;D[9]=d*A+h*M-r*P-de*R;
 auto low=o.low;auto high=o.high;auto wa=o.wa;
 // Worst negative contribution divided by 4*(1+ca)^n, for ||x||_1=1.
 double guard=0;
 for(int j=5;j<10;++j){
  double t=0;
  for(int i=0;i<6;++i)t=max(t,L[j][i].av()+D[j][i].av());
  for(int i=6;i<9;++i)t+=20*(L[j][i].av()+D[j][i].av());
  double p=(high[j]+wa[j])/low[0];
  if(!(p<.95))return 0;
  guard+=.25*mult[j]*t*power(p,ntest);
 }
 guard=guard*(1+1e-10)+eps;
 // A larger mean can compensate the derivative in either of groups 1 and 2.
 int dest=0;
 if(low[3]>low[dest])dest=3;
 if(low[4]>low[dest])dest=4;
 for(int j=0;j<5;++j){
  Q q=L[j]+slope(high[j],wa[j],ntest)*o.W[j];
  if(j==0)q=q-(3*guard)*I;
  if((j==2 || j==1) && high[j]+wa[j]+eps<low[dest]){
   Q reserve=L[dest]+slope(high[dest],wa[dest],ntest)*o.W[dest];
   if(dest==0)reserve=reserve-(3*guard)*I;
   q=q+.5*reserve;
   for(double sign:{-1.,1.}){
    sys[num++]=q+D[j]+(.5*sign)*D[dest];
    if(j==1)sys[num++]=q-D[j]+(.5*sign)*D[dest];
   }
  }else{
   sys[num++]=q+D[j];if(j!=2)sys[num++]=q-D[j];
  }
 }
 // Finite orders use 0.8^n times the exact directional derivative.
 for(int n=2;n<ntest;++n){
   Q q;
   for(int j=0;j<10;++j){
    double l=low[j]<.0001?0.:low[j],p=max(.0001,high[j]),y=wa[j];
    assert(y>=0 && y<2 && p<4);
    double av=(power((p+y)*.8,n)+power(max(.0001,p-y)*.8,n))*.5;
    double mn=power(l*.8,n);
    F m0(.5*(av+mn));m0.r=.5*(av-mn)+eps*(1+av);
    F m1(0);m1.r=av*min(1.,(l>0?n*y/l:1.))+eps*(1+av);
    double m2=.8*n*power(l*.8,n-1)*(1-1e-10);
    if(n<=8){
       F v=.8*(1+o.t[j]);double pp=v.dr(),w=power(v.v,n),b=n*power(v.v,n-1);
       assert(v.v>=0 && v.dr()<2);F f(w);for(int i=0;i<7;i++)f.g[i]=b*v.g[i];
       double tr=.5*n*(n-1)*pp*pp*power(v.av(),n-2),tw=.5*n*(n-1)*(.8*y)*(.8*y)*power(.8*(p+y),n-2);
       f.v+=.5*(tr+tw);f.r=b*v.r+.5*(tr+tw)+eps*(1+tw+tr+abs(w)+abs(b));m0=f;
    }
    q=q+mult[j]*(m0*L[j]+m1*D[j]+m2*o.W[j]);
   }
   sys[num++]=q;
 }
 return num;
}
using X=array<double,3>;
X operator+(X a,const X& b){for(int i=0;i<3;++i)a[i]+=b[i];return a;}
X operator-(X a,const X& b){for(int i=0;i<3;++i)a[i]-=b[i];return a;}
X operator*(double a,X b){for(double& t:b)t*=a;return b;}
double dot(X a,X b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}
X cross(X a,X b){return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};}
struct Cut{
 X a;double b;
 double val(X x) const{return b+dot(x,a);}
};
// Heuristic only. A solution must independently pass all lower-bound tests.
bool solve(Cut* cc,int m,X& p) {
 X t=cc[m].a;
 double v=dot(t,t);
 if(v<1e-20)return false;
 p=(-cc[m].b/v)*t;
 for(int j=0;j<m;++j){
  if(cc[j].val(p)>=-1e-10)continue;
  X z=cross(t,cc[j].a);double r=dot(z,z);
  if(r<1e-18*v)return false;
  X y=(1/r)*cross(z,t);
  X q=p-cc[j].val(p)*y;
  double l=-1e12,h=1e12;
  for(int k=0;k<j;++k){
   double a=dot(cc[k].a,z),b=cc[k].val(q);
   if(a>1e-14)l=max(l,-b/a);else if(a< -1e-14)h=min(h,-b/a);else if(b<-1e-10)return false;
  }
  if(h<l-1e-9)return false;
  p=q+min(h,max(l,0.))*z;
 }
 return true;
}

#include <fstream>
#include <string>
ifstream plan;
ofstream outplan;
bool replay=false;
thread_local string route;
thread_local size_t cursor;
void prepare(int argc,char** argv){
 assert(argc==1||argc==3);
 if(argc==1)return;
 if(string(argv[1])=="--emit"){outplan.open(argv[2],ios::binary);assert(outplan);}
 else {assert(string(argv[1])=="--check");plan.open(argv[2],ios::binary);assert(plan);replay=true;}
}
void finish(){
 if(replay)assert(plan.get()==EOF&&plan.eof()&&!plan.bad());
 if(outplan.is_open()){outplan.close();assert(outplan);}
}
bool try_leaf(){
 if(!replay)return true;
 assert(cursor<route.size()&&(route[cursor]=='V'||route[cursor]=='S'));
 return route[cursor]=='V';
}
void accept(char mark){
 if(replay){assert(cursor<route.size()&&route[cursor]==mark);++cursor;}
 else route.push_back(mark);
}

thread_local long long nft,ncut,ntotal;
struct Test{
 Q sys[60];int n;
 F basis[60];
 int ff;
 X fail1,fail2;
 int depth;
 // One quadratic Bernstein coefficient. x,y are dyadic triangle vertices.
 bool pair(X x,X y) {
  nft++;
  double z[6]={x[0]*y[0],x[0]*y[1]+x[1]*y[0],x[1]*y[1],x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2]};
  Cut cc[48];
  for(int j=0;j<6;++j){cc[j]={{0,0,0},18.};cc[j].a[j/2]=j%2?1.:-1.;}
  X p={0,0,0};int r=0;
  for(int m=6;m<47;++m){
   double worst=1e-8;int bad=-1;
   ncut++;
   for(int j=0;j<n;++j){
    if(j==r){
     F t;
     for(int i=0;i<6;++i) if(z[i])t=t+z[i]*sys[j][i];
     basis[j]=t;++r;
    }
    F t=basis[j];
    for(int i=0;i<3;++i)t=t+p[i]*sys[j][6+i];
    auto d=t.lo();if(!isfinite(d))return false;
    if(d<worst){
     worst=d;bad=j;
     if(j<10)break;
    }
   }
   // Reaching this line with bad==-1 means that all interval lower bounds exceed zero.
   if(bad==-1)return abs(p[0])<20&&abs(p[1])<20&&abs(p[2])<20;
   ff=bad;
   F t=basis[bad];auto& q=sys[bad];
   for(int i=0;i<3;++i)t=t+p[i]*q[6+i];
   auto bound=[&](const F& a,double sign){
    double b=a.v-(sign<0?-a.r:a.r);
    for(int j=0;j<G;++j)b-=(t.g[j]<0?-a.g[j]:a.g[j]);
    return b;
   };
   for(int i=0;i<3;++i)cc[m].a[i]=bound(q[6+i],p[i]);
   cc[m].b=bound(basis[bad],1)-2e-6;
   if(!solve(cc,m,p))return false;
  }
  return false;
 }
 // Split a failed edge, retest the three new edges and the new vertex.
 bool triang(X a,X b,X c,int dep,bool ab,bool bc,bool ca){
  ntotal++;
  if(ab&&bc&&ca)return true;
  if(dep<=0){fail1=a;fail2=b;return false;}
  int j=-1;double high=-1;
  auto pick=[&](bool pass,X x,X y,int i){
   if(pass)return;
   auto d=dot(x-y,x-y);
   if(d>high)j=i,high=d;
  };
  pick(ab,a,b,0);pick(bc,b,c,1);pick(ca,c,a,2);
  if(j==1)return triang(b,c,a,dep,bc,ca,ab);
  if(j==2)return triang(c,a,b,dep,ca,ab,bc);
  X d=.5*(a+b);
  if(!pair(d,d)){fail1=fail2=d;return false;}
  bool da=pair(d,a),db=pair(d,b),dc=pair(d,c);
  return triang(d,a,c,dep-1,da,ca,dc)&&triang(d,b,c,dep-1,db,bc,dc);
 }
 bool check(const Geo& o) {
  n=good(o,sys);
  if(n==0)return false;
  X a={1,0,0},b={0,1,0},c={0,0,1};
  if(!replay)for(X v:vector<X>{{.5,.21875,-.28125},{.5,.25,-.25},{0,.25,-.75}})if(!pair(v,v))return false;
  for(X v:{a,b,c})if(!pair(v,v)){fail1=fail2=v;return false;}
  for(double j:{1.,-1.})for(double l:{-1.,1.}){
   X u=j*b,v=l*c;
   if(!triang(a,u,v,depth,pair(a,u),pair(u,v),pair(v,a)))return false;
  }
  return true;
 }
};
