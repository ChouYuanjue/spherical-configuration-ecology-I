constexpr int ntest=23;
#include "../stationary/variation.hpp"
#include <omp.h>
struct Cnt{long long nodes,nok,nfail,nnear,nsplit;int dep;};
thread_local Cnt cnt;
bool run(Box o,int dep){
 cnt.nodes++;cnt.dep=max(dep,cnt.dep);
 auto b=o.get(0),x=o.get(1),y=o.get(2);
 if((y+x).lo()>.08||(y+x).hi()<-.08||(y-x).lo()>.08||(y-x).hi()<-.08){accept('G');return true;}
 Geo q(o);if(!q.feasible(.37000000001)||q.d.lo()>.03||q.d.hi()<-.03){accept('G');return true;}
 double hi=-1;
 for(int i=0;i<10;i++)hi=max(hi,q.high[i]+q.wa[i]-1);
 if(hi<.27999999){accept('G');return true;}
 Test t{};t.depth=13;
 if(try_leaf()&&t.check(q)){cnt.nok++;accept('V');return true;}
 accept('S');
 if(dep>=28||cnt.nodes>50000){
  if(cnt.nfail++==0){
   #pragma omp critical
   {cerr<<"open "<<dep<<" ";o.dump();}
  }
  return false;
 }
 double mx=0; int j=0;
 double w[7]={1.2,.9,1.,1.6,.24,.2,.65};
 for(int i=0;i<7;i++)if(o.r[i]*w[i]>mx)mx=o.r[i]*w[i],j=i;
 double u=o.r[j]*.5;o.r[j]=u+eps;
 if(j>=4 && o.t[4]==0 && o.t[5]==0 && o.t[6]==0){o.t[j]+=u;return run(o,dep+1);}
 o.t[j]-=u;
 if(!run(o,dep+1))return false;
 o.t[j]+=2*u;return run(o,dep+1);
}
bool verify(double b0,double b1,double xx,double yy,double zz,double hh,double kk,double jj){
 long long nodes=0,nok=0,open=0,cuts=0,pairs=0;int dep=0;
 int n=int(ceil((b1-b0)/.007)),m=int(ceil(xx/.006));
 vector<string> row(n*m);
 if(replay)for(auto &r:row)assert(getline(plan,r)&&!plan.eof());
 #pragma omp parallel for schedule(dynamic,1) num_threads(2) reduction(+:nodes,nok,open,pairs,cuts) reduction(max:dep)
 for(int i=0;i<n*m;i++){
  int j=i/m,l=i%m;
  double r=(b1-b0)/n,v=2*xx/m;
  Box o{{b0+(j+.5)*r,-xx+(l+.5)*v,0,0,0,0,0},{.5*r+1e-10,.5*v+1e-10,yy+1e-10,zz+1e-10,hh+1e-10,kk+1e-10,jj+1e-10}};
  cnt={};nft=ncut=0;route=row[i];cursor=0;
  assert(fegetround()==FE_TONEAREST);if(!run(o,0))open++;
  if(replay)assert(cursor==route.size());else row[i]=route;
  nodes+=cnt.nodes;nok+=cnt.nok;dep=max(dep,cnt.dep);pairs+=nft;cuts+=ncut;
 }
 if(outplan.is_open())for(auto &r:row)outplan<<r<<"\n";
 cout<<"nodes "<<nodes<<" ok "<<nok<<" open "<<open<<" depth "<<dep<<" pairs "<<pairs<<" it "<<cuts<<endl;

 return open==0;
}
int main(int argc,char**argv){
 prepare(argc,argv);
 if(!verify(.506,.538,.022,.025,.005,.010,.017,.004))return 1;
 if(!verify(.500,.564,.080,.016,.010,.020,.030,.008))return 1;
 finish();
 cout<<"PASS"<<endl;
}