// Exact fixed-point interval certificate (2^-36). All bound arithmetic is integer.
// Floating arithmetic is used only to choose a nonnegative Lagrange multiplier;
// its rounded integer value is re-evaluated by exact interval operations.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <iomanip>
#include <cmath>
#include <cassert>
#include <cstdint>
#include <limits>
#include <chrono>
using ll=int64_t;using Z=__int128_t;constexpr ll S=1LL<<36;
ll down(Z a,Z b){assert(b>0);Z q=a/b,r=a%b;if(r<0)--q;assert(q>=INT64_MIN&&q<=INT64_MAX);return (ll)q;}
ll up(Z a,Z b){assert(b>0);Z q=a/b,r=a%b;if(r>0)++q;assert(q>=INT64_MIN&&q<=INT64_MAX);return (ll)q;}
ll safe(Z a){assert(a>=INT64_MIN&&a<=INT64_MAX);return (ll)a;}
struct I{ll l,u;I(ll a=0):l(safe((Z)a*S)),u(l){}I(ll a,ll b):l(a),u(b){assert(a<=b);}static I rat(ll a,ll b){return I(down((Z)a*S,b),up((Z)a*S,b));}ll mid()const{return l+(u-l)/2;}double val()const{return double(mid())/S;}};
I operator+(I a,I b){return I(safe((Z)a.l+b.l),safe((Z)a.u+b.u));}
I operator-(I a){return I(safe(-(Z)a.u),safe(-(Z)a.l));}
I operator-(I a,I b){return a+(-b);}
I operator*(I a,I b){Z v[4]={(Z)a.l*b.l,(Z)a.l*b.u,(Z)a.u*b.l,(Z)a.u*b.u};return I(down(*std::min_element(v,v+4),S),up(*std::max_element(v,v+4),S));}
I operator/(I a,I b){assert(b.l>0);I r(down((Z)S*S,b.u),up((Z)S*S,b.l));return a*r;}
I sq(I a){Z m=(Z)a.l*a.l,n=(Z)a.u*a.u;return I(a.l<=0&&a.u>=0?0:down(std::min(m,n),S),up(std::max(m,n),S));}
ll root(Z a){assert(a>=0);ll n=(ll)std::sqrt((long double)a);while((Z)n*n>a)--n;while((Z)(n+1)*(n+1)<=a)++n;return n;}
I sqrtI(I a){assert(a.l>=0);ll l=root((Z)a.l*S),u=root((Z)a.u*S);return I(l,u+((Z)u*u<(Z)a.u*S));}
I powI(I a,int k){assert(a.l>=0);I b(1);while(k){if(k&1)b=b*a;k>>=1;if(k)a=a*a;}return b;}
I absI(I a){if(a.l>=0)return a;if(a.u<=0)return -a;return I(0,std::max(-a.l,a.u));}
using Box=std::array<I,4>;using Grad=std::array<I,4>;
struct Data{std::array<I,12> z;std::array<Grad,12> g;};
const std::array<int,12> mult={1,1,1,1,2,2,2,2,4,4,4,4};
const I scale=I::rat(3,4),q=I::rat(121,200),zc=scale*(1+q);
const int highinds[5]={0,4,6,8,11};
Data getdata(const Box& x){
 Data D;std::array<I,4> r;for(int i=0;i<4;++i)r[i]=sqrtI(1-sq(x[i]));
 for(int i=0;i<4;++i){D.z[i]=I::rat(3,2)*sq(x[i]);D.g[i]={};D.g[i][i]=3*x[i];}
 int j=4;for(auto p:{std::array<int,2>{0,1},std::array<int,2>{3,2}}){int a=p[0],b=p[1];for(int s:{1,-1}){D.z[j]=scale*(1-x[a]*x[b]+s*r[a]*r[b]);D.g[j]={};D.g[j][a]=scale*(-x[b]-s*x[a]*r[b]/r[a]);D.g[j][b]=scale*(-x[a]-s*x[b]*r[a]/r[b]);++j;}}
 // x=(a,b,c,d), signed heights (a,-b,c,-d)
 for(auto p:{std::array<int,3>{0,2,1},std::array<int,3>{0,3,-1},std::array<int,3>{1,2,-1},std::array<int,3>{1,3,1}}){int a=p[0],b=p[1],s=p[2];D.z[j]=scale*(1+s*x[a]*x[b]);D.g[j]={};D.g[j][a]=s*scale*x[b];D.g[j][b]=s*scale*x[a];++j;}
 return D;
}
struct Node{Box b;int depth;};
int main(int argc,char**argv){ll budget=argc>1?std::stoll(argv[1]):100000;ll qnum=argc>2?std::stoll(argv[2]):40;I zhi=scale*(1+I::rat(qnum,100));
 // largest shell necessarily among highinds after orientation a>=d, a>=b, d>=c.
 struct Ref {I h,md;std::array<I,64> power;int tail;};std::vector<Ref> refs;
 I r2=sqrtI(I(2));int tail=4;std::vector<I> heights={I::rat(1,3),I::rat(33,100),I::rat(325,1000),I::rat(32,100),I::rat(315,1000),I::rat(31,100),I::rat(305,1000),I::rat(30,100),I::rat(29,100),I::rat(28,100),I::rat(27,100)};
 for(auto h:heights){Ref R;R.h=h;R.md=48*sq(h-I::rat(1,3));
   I zA=scale*(1+h),zB=scale*(2*h),zC=scale*(1-h+(1-h)/r2),zD=scale*(1-h-(1-h)/r2);
   // all these normalized shells are <=1, the first at h=1/3 exactly.
   assert(zA.u<=S+2&&zB.u<=S&&zC.u<=S&&zD.u<=S);
   R.tail=64;for(int k=4;k<64;++k){R.power[k]=8*powI(zA,k)+4*powI(zB,k)+8*powI(zC,k)+8*powI(zD,k);if(powI(zhi,k).l>R.power[k].u){R.tail=k;break;}}
   if(R.tail>=64)continue;tail=std::max(tail,R.tail);refs.push_back(R);std::cout<<"reference "<<h.val()<<" tail "<<R.tail<<"\n";
 }
 assert(!refs.empty());std::cout<<"threshold="<<qnum<<"/100 tail="<<tail<<std::endl;
 Box start={I(0,I::rat(896,1000).u),I(0,I::rat(896,1000).u),I(0,I::rat(896,1000).u),I(0,I::rat(896,1000).u)};
 std::vector<Node> stack{{start,0}};ll nodes=0,geom=0,pass=0,maxdep=0;std::vector<ll> wins(refs.size(),0);auto t0=std::chrono::steady_clock::now();
 while(!stack.empty()&&nodes<budget){auto N=stack.back();stack.pop_back();auto B=N.b;++nodes;maxdep=std::max(maxdep,(ll)N.depth);
  if(B[0].u<B[3].l||B[0].u<B[1].l||B[3].u<B[2].l){++geom;continue;}
  Data D=getdata(B);bool bad=false;for(int e=0;e<12;++e)if(D.z[e].l>zc.u){bad=true;break;}if(bad){++geom;continue;}
  std::vector<int> high;for(int e:highinds)if(D.z[e].u>=zhi.l)high.push_back(e);if(high.empty()){++geom;continue;}
  // Natural bounds, intersect with pointwise cap and the high-shell disjunction.
  std::array<I,12> range;for(int e=0;e<12;++e)range[e]=I(std::max(0LL,(long long)D.z[e].l),std::min(zc.u,D.z[e].u));
  if(high.size()==1)range[high[0]].l=std::max(range[high[0]].l,zhi.l);
  I U=sq(B[0])+sq(B[1]),V=sq(B[2])+sq(B[3]);I md=2*sq(B[0]-B[1]+B[2]-B[3])+3*sq(U+V-I::rat(4,3))+sq(U-V);
  std::vector<int> live;for(int j=0;j<(int)refs.size();++j)if(j==0||md.l>=refs[j].md.u)live.push_back(j);
  std::array<I,12> pp=range;Box M;std::array<I,4> radii;for(int i=0;i<4;++i){ll m=B[i].mid();M[i]=I(m,m);ll w=std::max(m-B[i].l,B[i].u-m);radii[i]=I(w,w);}Data C=getdata(M);
  std::array<I,12> u,upow;for(int e=0;e<12;++e){ll m=std::clamp(C.z[e].mid(),ll(0),zc.u);u[e]=I(m,m);upow[e]=u[e];}
  int failedk=0,win=-1;ll localmargin=INT64_MAX;
  for(int k=2;k<=tail;++k){
   for(int j:live)if(k>=refs[j].tail){win=j;break;}if(win>=0)break;
   for(int e=0;e<12;++e)pp[e]=pp[e]*range[e];
   if(k<4){for(int e=0;e<12;++e)upow[e]=upow[e]*u[e];continue;}
   I nat;for(int e=0;e<12;++e)nat=nat+mult[e]*pp[e];ll lb=nat.l,upper=INT64_MIN;for(int j:live)upper=std::max(upper,refs[j].power[k].u);
   if(lb<=upper){
    std::array<I,12> alpha;I con;Grad g0{};for(int e=0;e<12;++e){alpha[e]=mult[e]*k*upow[e];con=con+mult[e]*(1-k)*upow[e]*u[e];for(int i=0;i<4;++i)g0[i]=g0[i]+alpha[e]*C.g[e][i];}
    ll worst=INT64_MAX;
    for(int h:high){double n=0,d=0;for(int i=0;i<4;++i){double w=C.g[h][i].val();n+=g0[i].val()*w;d+=w*w;}double et=d>1e-15?std::clamp(n/d,0.,1e5):0.;ll raw=(ll)std::floor(et*S);I eta(raw,raw);
      I L=con+eta*zhi;Grad g{};for(int e=0;e<12;++e){I coef=alpha[e]-(e==h?eta:I(0));L=L+coef*C.z[e];for(int i=0;i<4;++i)g[i]=g[i]+coef*D.g[e][i];}for(int i=0;i<4;++i)L=L-absI(g[i])*radii[i];worst=std::min(worst,L.l);
    }lb=std::max(lb,worst);
   }
   live.erase(std::remove_if(live.begin(),live.end(),[&](int j){return lb<=refs[j].power[k].u;}),live.end());
   if(live.empty()){failedk=k;break;}
   for(int e=0;e<12;++e)upow[e]=upow[e]*u[e];
  }
  if(win>=0){++pass;++wins[win];continue;}
  if(N.depth>=64){stack.push_back(N);std::cout<<"depth limit k="<<failedk; for(auto v:B) std::cout<<" ["<<std::setprecision(16)<<double(v.l)/S<<","<<double(v.u)/S<<"]";std::cout<<"\n";break;}
  int j=0;for(int i=1;i<4;++i)if(B[i].u-B[i].l>B[j].u-B[j].l)j=i;ll m=B[j].mid();auto lo=B,hi=B;lo[j].u=m;hi[j].l=m;stack.push_back({hi,N.depth+1});stack.push_back({lo,N.depth+1});
  if(nodes%10000==0)std::cout<<"nodes="<<nodes<<" pending="<<stack.size()<<" depth="<<N.depth<<std::endl;
 }
 std::cout<<"nodes="<<nodes<<" geom="<<geom<<" moments="<<pass<<" maxdepth="<<maxdep<<" remaining="<<stack.size()<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count()<<std::endl;
 if(!stack.empty())return 2;
 for(int j=0;j<(int)refs.size();++j)std::cout<<refs[j].h.val()<<":"<<wins[j]<<" ";std::cout<<std::endl;
}
