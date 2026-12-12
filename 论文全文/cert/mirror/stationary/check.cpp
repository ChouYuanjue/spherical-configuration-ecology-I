constexpr int ntest=28;
#include "variation.hpp"
#ifdef SHORT_RANGE
constexpr double T=.27700000001;
#else
constexpr double T=.28000000001;
#endif
int nodes=0,leaves=0,deep=0,attempt=0;
// Repeated necessary coordinate bounds, only while all odd coordinates are centered.
bool clip(Box& o) {
 double l[4],r[4];
 for(int i=0;i<4;++i) {l[i]=o.t[i]-o.r[i]-1e-12;r[i]=o.t[i]+o.r[i]+1e-12;}
 double H=o.r[4],K=o.r[5],D=o.r[6];
 for(int step=0;step<4;++step){
  auto c=F(l[0]),a=F(l[1]),b=F(l[2]),m=F(l[3]),C=F(r[0]),A=F(r[1]),B=F(r[2]),M=F(r[3]);
  auto s=root(1-C*C),S=root(1-c*c),w=root(1-A*A-H*H),u0=root(F(.5*(1-T)));
  auto x=T+B*C-m*s,y=.25*(T+1)-.5*(b*b+m*m),dh=(T-c*a)*inv(s);
  if(x.hi()<0||y.hi()<0||dh.hi()<0)return false;
  F de=y*inv(u0);
  auto v0=1-B*B-M*M-D*D-K*K-de*de;
  F u=F(max(u0.lo(),root(v0).lo())),p=T+A*B+H*K-w*u;
  if(p.hi()<0)return false;
  auto det=inv(s*b+c*m);
  H=min(H,dh.hi());D=min({D,((S*y+M*x)*det).hi(),((p+M*H+de)*inv(a)).hi()});K=min(K,((C*y+B*x)*det).hi());
  auto down=[&](int j,const F& f){l[j]=max(l[j],f.lo());};
  auto up=[&](int j,const F& f){r[j]=min(r[j],f.hi());};
  up(0,T*inv(a));up(1,T*inv(c));
  down(0,(m*s-T)*inv(B));down(1,(w*u-H*K-T)*inv(B));
  down(2,(s*m-T)*inv(C));down(2,(w*u-T-H*K)*inv(A));
  up(3,(T+B*C)*inv(s));
  down(3,root(.5*(1-T)-D*D-de*de));up(3,root(.5*(1+T)-b*b));up(2,root(.5*(1+T)-m*m));
  for(int j=0;j<4;++j)if(l[j]>r[j])return false;
 }
 for(int i=0;i<4;++i){o.t[i]=.5*(l[i]+r[i]);o.r[i]=.5*(r[i]-l[i])+1e-12;}
 o.r[4]=H;o.r[5]=K;o.r[6]=D;
 return true;
}
void go(Box o,int dep) {
 ++nodes;
 if(dep%2==0&&o.t[4]==0&&o.t[5]==0&&o.t[6]==0&&!clip(o)){accept('G');return;}
 auto c=o.get(0),a=o.get(1),b=o.get(2),m=o.get(3),h=o.get(4),k=o.get(5),d=o.get(6);
 if((c*a).lo()>T){accept('G');return;}
 if((2*(b*b+m*m)-1).lo()>T){accept('G');return;}
 auto hb=(T-(c*a).lo()+eps)/root(1-c*c).lo()+eps;
 if(o.t[4]==0&&o.r[4]>hb)o.r[4]=hb;
 Geo q(o,true);
 if(!q.feasible(T)){accept('G');return;}
 Test test{};test.depth=14;
 if(dep>=3&&try_leaf()){
  attempt++;
  if(test.check(q)){deep=max(dep,deep);leaves++;accept('V');return;}
 }
 accept('S');
 if(dep>=32){
  cerr<<"fail dep "<<dep<<" eq "<<test.ff<<" x ";for(double d:test.fail1)cerr<<d<<" ";cerr<<" ";o.dump();exit(1);
 }
 int i=0;double mx=0;
 V w={1,1,1.25,1.7,.070,.085,.085};
 for(int j=0;j<G;++j){
  double h=o.r[j]*w[j];
  if(h>mx)i=j,mx=h;
 }
 double half=.5*o.r[i],center=o.t[i];o.r[i]=half+eps;
 if(!(i>=4&&o.t[4]==0&&o.t[5]==0&&o.t[6]==0)){o.t[i]=center-half;go(o,dep+1);}
 o.t[i]=center+half;go(o,dep+1);
}
int main(int argc,char**argv){
 prepare(argc,argv);
 if(replay)assert(getline(plan,route)&&!plan.eof());
 assert(fegetround()==FE_TONEAREST);
 constexpr double l=.03000000001;
 Box b{{.53125,.53125,.5,.6171875,0,0,0},{.09375,.09375,.04000000001,.04000000001,l,l,l}};
 go(b,0);
 if(replay)assert(cursor==route.size());
 if(outplan.is_open())outplan<<route<<"\n";
 finish();
 cout<<"PASS. T <= "<<fixed<<setprecision(3)<<T<<"; abs(h), abs(k), abs(d) <= .03\n";
 cout<<"nodes "<<nodes<<" attempts "<<attempt<<" success "<<leaves<<" depth "<<deep<<" pairs "<<nft<<" iterations "<<ncut<<"\n";
}
