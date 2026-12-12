#include "../comparison.hpp"
const Mask hints[4]={0,35,8243,3};
bool rightside;
constexpr int G=7;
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
 double p=a.dr(),q=b.dr(),pos=p*q,neg=p*q;
 double plus=a.r+b.r,minus=plus;
 for(int i=0;i<G;i++){plus+=abs(a.g[i]+b.g[i]);minus+=abs(a.g[i]-b.g[i]);}
 pos=min(pos,.25*sq(plus));neg=min(neg,.25*sq(minus));
 s.v+=.5*(pos-neg);
 s.r=.5*(pos+neg)+abs(a.v)*b.r+abs(b.v)*a.r+eps*(1+sq(a.av()+b.av()));return s;
}
F operator*(double a,F b){
 b.r=abs(a)*b.r+eps*(1+abs(a)*b.av());
 b.v*=a;for(double& u:b.g)u*=a;return b;
}
F inv(const F& a){
 assert(a.lo()>.1);F s(1/a.v);
 double t=s.v*s.v; for(int i=0;i<G;++i)s.g[i]=-t*a.g[i];
 s.r=t*(a.r+.5*a.dr()*a.dr()/a.lo())+eps*(1+t*a.av()+s.v+t*a.dr()*a.dr()/a.lo());s.v+=.5*t*a.dr()*a.dr()/a.lo();
 return s;
}
F root(const F& a){
 assert(a.lo()>.1);F s(sqrt(a.v)); double t=.5/s.v;
 for(int i=0;i<G;++i)s.g[i]=t*a.g[i];
 double h=a.dr()/(s.v+sqrt(a.lo()));
 s.r=t*(a.r+.5*h*h)+eps*(1+t*a.av()+s.v+t*h*h);s.v-=.5*t*h*h;
 return s;
}
F sq(const F& a){
 F b(a.v*a.v);for(int i=0;i<G;i++)b.g[i]=2*a.v*a.g[i];
 double t=0.5*sq(a.dr());b.v+=t;b.r=2*abs(a.v)*a.r+t+eps*(1+sq(a.av()));
 return b;
}

bool region(F c,F a,F m,F b,F x,F z,F h,F k,F d){
 F y=(c+a)*.5-b;
 if(rightside)return max({z.av(),h.av(),k.av(),d.av(),y.av()})<.0199999&&x.av()<.0299999;
 return ((b.lo()>.506001&&b.hi()<.538&&x.av()<.022&&z.av()<.004999&&h.av()<.009999&&k.av()<.01699&&(b*d+m*k).av()<.00399) || z.av()<.0099999&&h.av()<.0199999&&b.lo()>.500001&&y.av()<.0159999&&(b*d+m*k).av()<.0079999);
}
int test(B cen,B rad){
 F f[7];for(int i=0;i<7;i++){f[i].v=cen[i];f[i].g[i]=rad[i];}
 auto [b,x,y,z,h,k,d]=f;
 F p=b+y,c=p+x,a=p-x;
 if((c-b).lo()>.08||(c-b).hi()<-.08||(a-b).lo()>.08||(a-b).hi()<-.08)return 1;
 F b2=sq(b),mm0=root(.5*(1-b2)),m=mm0+z,m2=.5*(1-b2)+2*mm0*z+sq(z);
 F s=root(1-sq(c)),r=root(1-sq(a)-sq(h));
 F J=b*d+m*k, u2=1-b2-m2-sq(k)-sq(d);
 F U=u2+2*J,V=u2-2*J;
 if(U.hi()<.315||V.hi()<.315)return 1;
 if(min(U.lo(),V.lo())<.12)return -2;
 F u=root(U),v=root(V);
 F l=(u+v)*.5;
 F a1=sq(p)-sq(x),a2=s*h;
 F g=2*(b2+m2+sq(k)+sq(d))-1;
 F t1=-b*c+m*s,t2=c*d-s*k,t3=-b*c-m*s,t4=c*d+s*k;
 F q1=-a*b-h*k,q2=a*d+m*h;
 F de=J*inv(l);
 F t5=q1+r*l,t6=q2+r*de,t7=q1-r*l,t8=q2-r*de;
 F ed[16]={2*sq(c)-1,2*(sq(a)+sq(h))-1,g-4*J,g+4*J,
 a1+a2,a1-a2,t1+t2,t1-t2,t3+t4,t3-t4,t5+t6,t5-t6,t7+t8,t7-t8,
 1-2*(m2+sq(d)+sq(de)),2*(b2+sq(k)+sq(de))-1};
 Data dc; double T=-1,hi=-1;

 B rr={1,1,1,1,1,1,1};
 for(int i=0;i<16;i++){
   F &e=ed[i];T=max(T,e.lo());hi=max(hi,e.hi());

   dc.ed[i]=make(e.v,e.g,rr,e.r+guard62);assert(e.av()<10. && dc.ed[i].size()<10.);
 }
 if(T>.370001||hi<.279999)return 2;
 if(region(c,a,m,b,x,z,h,k,d))return 3;
 F D=2*(sq(p)+sq(x)+b2+sq(d))-4./3;
 F W=-2*p*x+2*(2*mm0*z+sq(z))+sq(h)+2*sq(k)+sq(d);
 // Fyy/2-4/3 + D/2 = -2px+2m² -1+b²+h²+2k²+d²
 F M[5]={2*y,h-2*k,D,W,a*h+2*b*k+2*m*d};
 for(int i=0;i<5;i++){
   double scale=1/sqrt(i<2?24.:i==2?16.:12.);
   dc.er[i]=M[i].r*scale+guard62;dc.mom[i]=make(M[i].v,M[i].g,rr);
   for(double&v:dc.mom[i].v)v*=scale;
   dc.mom[i].b*=scale;
   assert(M[i].av()<10. && dc.mom[i].size()+dc.er[i]<10.);
 }

 return compare(dc,rad,4.);
}
struct Job {B c,r;};
struct Totals {long long n,lp,it,v[7],nalt;int d;bool ok;};
vector<Job> pending;
void saveStats(Totals& p,bool ok){
 p.ok=ok;p.nalt=trials;p.n=nodes;p.d=dep;p.lp=nLP;p.it=nIt;
 for(int j=1;j<=6;j++)p.v[j]=cnt[j];
}
void resetStats(){
 trials=0;dep=0;nodes=0;nLP=0;nIt=0;fill(cnt,cnt+120,0);
}
thread_local bool collecting=false;
double iw[]={1.7,1.,1.,1.3,1.,1.,1.};

bool visit(B c,B r,int depth){
 if(depth==16&&collecting){pending.push_back({c,r});return true;}
 nodes++;dep=max(dep,depth);int k=-1;
 bool evaluate=(mode!=Read || work.next());
 if(evaluate){
   proposal=mode==Read ? work.next():0;
   policy=mode==Read ? work.next():0;
   if(mode==Read)policy+=2*work.next();
   k=test(c,r);
   if(mode==Read)assert(k>0&&(k==5||(proposal==0&&policy==0)));
 }
 if(mode==Emit){work.add(k>0);if(k>0){
    int h=k==5?choosePolicy():0;
    work.add(proposal);work.add(h&1);work.add(h>>1);
   }}
 if(k>0){cnt[k]++;return true;}

 if(depth>57||nodes>2000000){
   cout<<"OPEN "<<nodes<<" d="<<depth<<" reason "<<k<<endl;
   for(int j=0;j<7;j++)cout<<c[j]<<" ";cout<<endl;return false;}
 int j=0;for(int i=1;i<7;i++)if(iw[i]*r[i]>iw[j]*r[j])j=i;
 assert(r[j]>0. && ldexp(r[j],42)>=1.);
 r[j]*=.5;assert(ldexp(r[j],45)==floor(ldexp(r[j],45)));c[j]-=r[j];if(!visit(c,r,depth+1))return false;
 c[j]+=2*r[j];return visit(c,r,depth+1);
}

void prove(bool tail){
 rightside=tail;

 trials=0;dep=0;nodes=0;nLP=0;nIt=0;
 fill(cnt,cnt+120,0);
 B lo={.4658203125,-.080078125,-.025390625,-.03515625,0,-.0302734375,-.0302734375};
 B hi={.5634765625,.080078125,.025390625,.03515625,.0302734375,.0302734375,.0302734375},c,r;
 if(rightside){lo[0]=.5634765625;hi[0]=.6142578125;}
 for(int i=0;i<7;i++){c[i]=(lo[i]+hi[i])*.5;r[i]=(hi[i]-lo[i])*.5;}
 work=Bits{};work.bit=pos;
 pending.clear();collecting=true;
 if(!visit(c,r,0))exit(1);
 collecting=false;
 int n0=int(pending.size());vector<Totals> parts(n0+1);
 saveStats(parts[n0],true);
 vector<Bits> tr(n0);
 vector<size_t> ends(n0);
 if(mode==Emit)emit(work);
 if(mode==Read){
   work.pad();
   for(int i=0;i<n0;i++){tr[i].bit=work.bit;ends[i]=skip(work);}
   pos=work.bit;
 }
 work=Bits{};
 #pragma omp parallel for schedule(dynamic,1) num_threads(3)
 for(int i=0;i<n0;i++){
  assert(fegetround()==FE_TONEAREST);
  collecting=false;resetStats();
  const auto &job=pending[i];
  work=std::move(tr[i]);
  saveStats(parts[i],visit(job.c,job.r,16));
  if(mode==Read){work.pad();assert(work.bit==ends[i]);}
  tr[i]=std::move(work);
 }
 resetStats();
 if(mode==Emit)for(const auto &v:tr)emit(v);
 for(const auto &p:parts){
   trials+=p.nalt;
   if(!p.ok)exit(1);
   nodes+=p.n;dep=max(dep,p.d);nLP+=p.lp;nIt+=p.it;
   for(int j=1;j<=6;j++)cnt[j]+=p.v[j];
 }
 cout<<"Shifted heights "<<trials<<endl;
 cout<<"Subtrees "<<n0<<endl;
 cout<<(tail?"Upper":"Lower")<<" nodes "<<nodes<<" depth "<<dep<<" LP "<<nLP<<" cuts tested "<<nIt<<endl;
 long long k=0;
 for(int i=1;i<=6;i++){cout<<i<<" "<<cnt[i]<<endl;k+=cnt[i];}
 assert(2*k==nodes+1 && !cnt[6]);
}
int main(int argc,char**argv){
 if(argc==3&&string(argv[1])=="--emit"){
   mode=Emit;trace.open(argv[2],ios::binary);assert(trace);
 }else if(argc==3&&string(argv[1])=="--check"){
   mode=Read;
   ifstream fin(argv[2],ios::binary);assert(fin);
   input.assign(istreambuf_iterator<char>(fin),istreambuf_iterator<char>());
   assert(!fin.bad());
 }else assert(argc==1);
 pre();

 prove(false);prove(true);
 if(mode==Read)assert(pos==8*input.size());
 if(mode==Emit){trace.close();assert(trace);}
 cout<<"PASS"<<endl;
}
