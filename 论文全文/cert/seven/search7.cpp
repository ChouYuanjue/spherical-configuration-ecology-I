// deterministic interval contractor for seven-point design cap.
// Signed 64-bit fixed point, products/division in signed 128 bit, outward rounding.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <chrono>
using namespace std;
using Z=int64_t;using W=__int128_t;constexpr Z S=1LL<<40;
Z flo(W a,W b){assert(b>0);W v=a>=0?a/b:-((-a+b-1)/b);assert(v>=INT64_MIN && v<=INT64_MAX);return Z(v);}
// Only for division immediately intersected with a variable in [0,2].
// Clipping to [-4,4] preserves every such intersection.
Z bounded_flo(W a,W b){assert(b>0);W v=a>=0?a/b:-((-a+b-1)/b);return Z(max(-W(4)*S,min(W(4)*S,v)));}
Z bounded_cei(W a,W b){return -bounded_flo(-a,b);}
Z cei(W a,W b){return -flo(-a,b);} struct I{Z l,h;};
I rat(Z a,Z b=1){return {flo(W(a)*S,b),cei(W(a)*S,b)};}
I add(I a,I b){return {a.l+b.l,a.h+b.h};} I sub(I a,I b){return {a.l-b.h,a.h-b.l};}
I mul(I a,I b){W v[4]={W(a.l)*b.l,W(a.l)*b.h,W(a.h)*b.l,W(a.h)*b.h};return {flo(*min_element(v,v+4),S),cei(*max_element(v,v+4),S)};}
I divi(I a,I b){assert(b.l>0);W p=W(a.l)*S,q=W(a.h)*S;return {bounded_flo(p,p>=0?b.h:b.l),bounded_cei(q,q>=0?b.l:b.h)};}
Z isq(W a){assert(a>=0);Z k=(Z)sqrtl((long double)a);while(W(k+1)*(k+1)<=a)++k;while(W(k)*k>a)--k;return k;}
I root(I a){assert(a.h>=0);Z l=isq(W(max(Z(0),a.l))*S),h=isq(W(a.h)*S);return {l,h+(W(h)*h<W(a.h)*S)};}
I sq(I a){assert(a.l>=0);return mul(a,a);}
int ids[7][7],ei[21],ej[21];
using Box=array<I,21>;I Q,rs,ds,c,k,weak,strong,one;
bool cut(I &a,I b){a.l=max(a.l,b.l);a.h=min(a.h,b.h);return a.l<=a.h;}
bool has(I a,I b){return max(a.l,b.l)<=min(a.h,b.h);}
I get(const Box&b,int i,int j){return i==j?rat(0):b[ids[i][j]];}
// Exact upper on squared norm with fixed row sum: simple shifted chord bound,
// using common max slope? use interval component max/min plus linear chord relaxation.
// LP of chord envelopes on a bounded simplex, greedy by slopes, is a valid upper.
bool rowchord(const Box& b,int i){
 vector<pair<Z,Z>> p; I base=rat(0); Z L=0; for(int j=0;j<7;j++)if(i!=j){I a=get(b,i,j);L+=a.l; base=add(base,sq({a.l,a.l}));p.push_back({a.l+a.h,a.h-a.l});}
 Z extra=rs.h-L;if(extra<0)return false;sort(p.rbegin(),p.rend());for(auto [s,v]:p){Z z=min(extra,v);extra-=z;base.h+=cei(W(s)*z,S);}return base.h>=ds.l;
}
// Reference-centered quadratic exact identity, all coefficients interval-enclosed.
struct Ref {Box w;array<int,21> map;};vector<Ref> tab;
I Ji[21][21],wcoef[18];int rid[18],ac[4],ri[28],rj[28];
void read_tables(){ifstream f("local7_tables.txt");assert(f);for(int t=0;t<4;t++){Ref z;for(auto &v:z.map)f>>v;for(auto &a:z.w)f>>a.l>>a.h;tab.push_back(z);}for(auto &r:Ji)for(auto &a:r)f>>a.l>>a.h;for(auto &a:wcoef)f>>a.l>>a.h;for(auto &a:rid)f>>a;for(auto &a:ac)f>>a;assert(f);int z=0;for(int i=0;i<7;i++)for(int j=i;j<7;j++){ri[z]=i;rj[z]=j;z++;}}
I neg(I a){return {-a.h,-a.l};}
I sqsigned(I a){if(a.l>=0)return mul(a,a);if(a.h<=0)return mul(a,a);return {0,cei(W(max(-a.l,a.h))*max(-a.l,a.h),S)};}
bool refcontract(Box &b){
 // Any reference may be used. Choose the closest box center, minimizing interval dependency.
 const Ref* best=nullptr;Z bestd=INT64_MAX;
 for(auto &t:tab){Z d=0;for(int i=0;i<21;i++)d=max(d,max(abs(b[i].l-t.w[i].h),abs(b[i].h-t.w[i].l)));if(d<bestd){bestd=d;best=&t;}}
 if(bestd>S/3)return true;
 auto &t=*best;Box h;for(int i=0;i<21;i++)h[i]=sub(t.w[t.map[i]],b[t.map[i]]); // H = G-G* = W*-W
 I rhs[21];
 for(int i=0;i<18;i++){rhs[i]=rat(0);int z=rid[i]-7;if(z<0)continue;int a=ri[z],bb=rj[z];I v=rat(0);for(int k=0;k<7;k++)if(k!=a&&k!=bb){I x=h[ids[a][k]],y=h[ids[bb][k]];v=add(v,a==bb?sqsigned(x):mul(x,y));}rhs[i]=neg(v);}
 I sum=rat(0);for(int j=0;j<18;j++)sum=add(sum,mul(wcoef[j],rhs[j]));
 if(sum.l>0)return false;sum.h=min(sum.h,Z(0));
 for(int a:ac){if(!cut(h[a],{sum.l,0}))return false;auto e=t.map[a];if(!cut(b[e],sub(t.w[e],h[a])))return false;}
 for(int j=0;j<4;j++){I ss=rat(0);for(int k=0;k<4;k++)if(k!=j)ss=add(ss,h[ac[k]]);if(!cut(h[ac[j]],sub(sum,ss)))return false;}
 for(int j=0;j<3;j++)rhs[18+j]=sub(h[ac[j+1]],h[ac[0]]);
 for(int i=0;i<21;i++){I v=rat(0);for(int j=0;j<21;j++)v=add(v,mul(Ji[i][j],rhs[j]));if(!cut(b[t.map[i]],sub(t.w[t.map[i]],v)))return false;}
 return true;
}
bool contract(Box &b, int g){
 for(int iter=0;iter<14;iter++){
 Z before=0;for(auto a:b)before+=a.h-a.l;
 if(g==5){ // canonical order under automorphisms of P3+2P2
  for(auto [a,b1]:vector<pair<int,int>>{{ids[1][2],ids[0][1]},{ids[0][3],ids[0][4]},{ids[0][5],ids[0][6]},{ids[0][3],ids[0][5]}}){
   if(b[a].l>b[b1].h)return false;
   b[a].h=min(b[a].h,b[b1].h);b[b1].l=max(b[b1].l,b[a].l);
  }
 }
 for(int i=0;i<7;i++){
 I sum=rat(0),ss=rat(0);for(int j=0;j<7;j++)if(i!=j){auto a=get(b,i,j);sum=add(sum,a);ss=add(ss,sq(a));}
 if(!has(sum,rs)||!has(ss,ds)||!rowchord(b,i))return false;
 for(int j=0;j<7;j++)if(i!=j){auto &a=b[ids[i][j]];I old=a;I o={sum.l-old.l,sum.h-old.h};if(!cut(a,sub(rs,o)))return false;I s2=sq(old);I v=sub(ds,{ss.l-s2.l,ss.h-s2.h});if(v.h<0||!cut(a,root(v)))return false;}
 }
 for(int e=0;e<21;e++){
 int i=ei[e],j=ej[e];I terms[7],sum=rat(0);for(int l=0;l<7;l++)if(l!=i&&l!=j){terms[l]=mul(get(b,i,l),get(b,j,l));sum=add(sum,terms[l]);}
 if(!cut(b[e],divi(sub(k,sum),c)))return false;
 I target=sub(k,mul(c,b[e]));
 for(int l=0;l<7;l++)if(l!=i&&l!=j){I need=sub(target,{sum.l-terms[l].l,sum.h-terms[l].h});if(need.h<0)return false;I &a=b[ids[i][l]],&bb=b[ids[j][l]];if(bb.l>0&&!cut(a,divi(need,bb)))return false;if(a.l>0&&!cut(bb,divi(need,a)))return false;
 // even when lower zero, nonzero product forces lower positive
 if(need.l>0){if(bb.h<=0||!cut(a,{bounded_flo(W(need.l)*S,bb.h),2*S}))return false;if(a.h<=0||!cut(bb,{bounded_flo(W(need.l)*S,a.h),2*S}))return false;}
 }
 }
 if(g==5&&!refcontract(b))return false;
 Z after=0;for(auto a:b)after+=a.h-a.l;if(before-after<max(Z(16),before/1000))break;
 }
 return true;
}
int main(int argc,char**argv){int g=argc>1?stoi(argv[1]):0;long long limit=argc>2?stoll(argv[2]):1000000; string out=argc>3?argv[3]:"frontier.txt";
 int z=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){ids[i][j]=ids[j][i]=z;ei[z]=i;ej[z]=j;z++;}
 // q0 enclosed using exact decimal rational endpoints (verified separately).
 Q={rat(270701822747182LL,1000000000000000LL).l,rat(270701822747184LL,1000000000000000LL).h};one=rat(1);
 rs=add(one,mul(rat(6),Q)); c=add(rat(1,3),mul(rat(2),Q));
 // k=(r-a)(r-b)/7 = (7q+7/3)*(7q)/7=7q(q+1/3)
 k=mul(rat(7),mul(Q,add(Q,rat(1,3))));
 ds=add(k,mul(add(rat(4,3),Q),sub(one,Q)));
 strong=add(Q,rat(607,1000));weak=strong;
 vector<vector<pair<int,int>>> G={{{0,1},{1,2},{2,3},{3,4},{4,5},{5,6}},{{0,1},{1,2},{2,3},{3,4},{4,5},{5,6},{6,0}},{{0,1},{1,2},{2,3},{3,4},{5,6}},{{0,1},{1,2},{2,3},{3,4},{4,0},{5,6}},{{0,1},{1,2},{2,3},{4,5},{5,6}},{{0,1},{1,2},{3,4},{5,6}}};
 Box b;for(auto &a:b)a={0,weak.h};for(auto [i,j]:G[g])b[ids[i][j]]={strong.l,add(one,Q).h};
 vector<Box> refs;
 if(g==5){read_tables();ifstream f("local7_ref.txt");assert(f);Box x;while(f>>x[0].l>>x[0].h){for(int i=1;i<21;i++)f>>x[i].l>>x[i].h;assert(f);refs.push_back(x);}assert(refs.size()==4);}
 auto absorb=[&](const Box &x){for(auto &ref:refs){bool ok=true;for(int i=0;i<21;i++)if(max(x[i].h-ref[i].l,ref[i].h-x[i].l)>S/400){ok=false;break;}if(ok)return true;}return false;};
 vector<Box> stack{b};long long nodes=0,closed=0,absorbed=0;Z minwidth=S;auto start=chrono::steady_clock::now();
 while(!stack.empty()&&nodes<limit){b=stack.back();stack.pop_back();nodes++;if(!contract(b,g)){closed++;continue;}if(absorb(b)){absorbed++;continue;}
 int e=0;for(int j=1;j<21;j++)if(b[j].h-b[j].l>b[e].h-b[e].l)e=j;
 Z width=b[e].h-b[e].l;minwidth=min(minwidth,width);if(width<=4){stack.push_back(b);break;}
 Z m=b[e].l+width/2;auto a=b;a[e].h=m;b[e].l=m;stack.push_back(b);stack.push_back(a);
 }
 ofstream f(out);for(auto &b:stack){for(auto a:b)f<<a.l<<' '<<a.h<<' ';f<<'\n';}
 cout<<"case "<<g<<" nodes "<<nodes<<" closed "<<closed<<" absorbed "<<absorbed<<" pending "<<stack.size()<<" minwidth "<<double(minwidth)/S<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
