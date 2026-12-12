// Angular and moment comparison for FFPPP. Interval primitives adapted from mirror.cpp.
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std; using I=long long; using W=__int128_t;
const I S=1LL<<40; const int M=1<<16; const I STEP=S/M;
I dn(W a,W b){assert(b>0);W q=a>=0?a/b:-((-a+b-1)/b);assert(q>-(W(1)<<63)&&q<(W(1)<<63));return (I)q;} I up(W a,W b){return -dn(-a,b);}
I ml(I a,I b){return dn((W)a*b,S);} I mh(I a,I b){return up((W)a*b,S);}
struct R{I l,h; R(I a=0):l(a),h(a){} R(I a,I b):l(a),h(b){assert(a<=b);}};
R operator+(R a,R b){return {a.l+b.l,a.h+b.h};} R operator-(R a,R b){return {a.l-b.h,a.h-b.l};} R operator-(R a){return {-a.h,-a.l};}
R operator*(R a,R b){W p[]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {dn(*min_element(p,p+4),S),up(*max_element(p,p+4),S)};}
R rat(I a,I b=1){return {dn((W)a*S,b),up((W)a*S,b)};} R times(R a,I k){return k>=0?R(a.l*k,a.h*k):R(a.h*k,a.l*k);} R divi(R a,I k){assert(k>0);return {dn(a.l,k),up(a.h,k)};}
R inv(R a){assert(a.l>0);return {dn((W)S*S,a.h),up((W)S*S,a.l)};} R operator/(R a,R b){return a*inv(b);}
R square(R a){I mn=max({0LL,a.l,-a.h}),mx=max(abs(a.l),abs(a.h));return {ml(mn,mn),mh(mx,mx)};}
R power(R a,int n){assert(n>=0&&a.l>=0);R r(S);while(n){if(n&1)r=r*a;n>>=1;if(n)a=a*a;}return r;}
R atan_inv(int n){R t=rat(1,n),v(0);for(int j=0;j<32;j++){R q=divi(t,2*j+1);v=j%2?v-q:v+q;t=t*rat(1,n*n);}return v+R(0,up(t.h,65));}
R PI; vector<R> cs(M+1); R cosTaylor(R x){R y=square(x),t(S),v(S);for(int j=1;j<=18;j++){t=divi(t*y,(2*j-1)*(2*j));v=j%2?v-t:v+t;} // 4^38/38! < 2^-45, see proof
return {max(-S,v.l-1),min(S,v.h+1)};}
void init(){PI=times(atan_inv(5),16)-times(atan_inv(239),4);assert(PI.l>3*S&&PI.h<4*S);for(int j=0;j<=M;j++)cs[j]=cosTaylor(PI*R(j*STEP));}
R cp(I x){assert(0<=x&&x<=S);int j=x/STEP;I u=x-j*STEP;if(!u)return cs[j];assert(j<M);R a=cs[j],b=cs[j+1];I er=up((W)2*STEP*STEP,S);return {max(-S,dn((W)a.l*(STEP-u)+(W)b.l*u,STEP)-er),min(S,up((W)a.h*(STEP-u)+(W)b.h*u,STEP)+er)};}
R cosine(R x){return {cp(x.h).l,cp(x.l).h};}
R sine(R x){R d=x-rat(1,2);I l=max({0LL,d.l,-d.h}),h=max(abs(d.l),abs(d.h));return cosine(R(l,h));}
R ref(int n){R a=rat(2),b=rat(1);for(int j=2;j<=n;j++){R c=b-divi(a,8);a=b;b=c;}return rat(8)+times(power(rat(1,2),n),4)+times(n==0?a:b,8);}

int n; R A,B,C[4],threshold; vector<R> hcoef;
R fn(R t){R v=rat(3,4)*(rat(1)+t);v.l=max(0LL,v.l);return power(v,n);}
R fd(R t){return times(power(rat(3,4)*(rat(1)+t),n-1)*rat(3,4),n);}

R unit(R x){return R(max(-S,x.l),min(S,x.h));}
R residue(R t){ // exact Hermite divided-difference polynomial
 R x=rat(3,4)*(rat(1)+unit(t));x.l=max(0LL,x.l);
 R p(0);for(int j=0;j<=(n-4);j++)p=p*x+hcoef[j];
 return square(x-A)*square(x-B)*p;
}
void prep(int m,int a,int b){
 n=m;R aa=rat(a,1000),bb=rat(b,1000),w=bb-aa;
 R c2=(fn(bb)-fn(aa)-fd(aa)*w)/square(w),c3=(fd(bb)-fd(aa)-times(c2*w,2))/square(w);
 C[0]=fn(aa)-aa*fd(aa)+square(aa)*c2-square(aa)*bb*c3;
 C[1]=fd(aa)-times(aa*c2,2)+(square(aa)+times(aa*bb,2))*c3;
 C[2]=c2-(times(aa,2)+bb)*c3;C[3]=c3;
 for(int i=1;i<=3;i++)assert(C[i].l>0);
 threshold=divi(ref(n)-(times(C[0],28)-times(C[1],4)+rat(20,3)*C[2]-times(C[3],4)),4);
 

 A=rat(3,4)*(rat(1)+aa); B=rat(3,4)*(rat(1)+bb);
 hcoef.assign(n-3,R(0));hcoef[0]=rat(1);
 for(auto a:{A,A,B,B})for(int j=1;j<=n-4;j++)hcoef[j]=hcoef[j]+a*hcoef[j-1];
}

struct Box{R x[4];int depth;};
R cap,lam,mu,nu,goal,single;bool tail;
R clip(R t){return R(max(-S,min(t.l,cap.h)),max(-S,min(t.h,cap.h)));}
R cxy(R t){if(t.h<=S)return cosine(t);if(t.l>=S)return cosine(rat(2)-t);return R(-S,max(cp(t.l).h,cp(2*S-t.h).h));}
R sy(R t){return t.h<=S?sine(t):-sine(rat(2)-t);}
R RR(R t){
 if(tail)return fn(t);
 return residue(t);
}
R Rd(R t){return fd(t)-C[1]-t*(times(C[2],2)+times(C[3],3)*t);}
struct Terms {R t[10];R g[10][4];};
Terms geometry(R *p,bool center){
 R a=p[0],b=p[1],x=p[2],y=p[3];R z=sine(a),w=sine(b),u=cosine(a),v=cosine(b),cx=cosine(x),cy=cosine(y),cz=cxy(x+y);
 Terms e{};e.t[0]=cosine(times(a,2));e.t[1]=cosine(times(b,2));e.t[2]=u*cx;e.t[3]=u*v*cy+z*w;
 e.t[4]=u*v*cy-z*w;e.t[5]=v*cz;
 e.t[6]=cz;e.t[7]=u*cy;e.t[8]=v;
 if(center){
  R sx=sine(x),ss=sine(y),sz=sy(x+y);
  e.g[0][0]=-times(sine(times(a,2)),2);e.g[1][1]=-times(sine(times(b,2)),2);
  e.g[2][0]=-z*cx;e.g[2][2]=-u*sx;
  e.g[3][0]=-z*v*cy+u*w;e.g[3][1]=-u*w*cy+z*v;e.g[3][3]=-u*v*ss;
  e.g[4][0]=-z*v*cy-u*w;e.g[4][1]=-u*w*cy-z*v;e.g[4][3]=-u*v*ss;
  e.g[5][1]=-w*cz;e.g[5][2]=e.g[5][3]=-v*sz;
  e.g[6][2]=e.g[6][3]=-sz;e.g[7][0]=-z*cy;e.g[7][3]=-u*ss;e.g[8][1]=-w;
 }
 return e;
}
R absr(R a){return R(max({0LL,a.l,-a.h}),max(abs(a.l),abs(a.h)));}
bool certify(Box z,R threshold){
 auto e=geometry(z.x,false); int count=tail?4:6;
 for(int i=0;i<count;i++)if(e.t[i].l>cap.h)return true;
 R w[9]={rat(1),rat(1,2),rat(2),rat(2),rat(2),rat(2),mu,times(mu,2),mu};
 R low=lam*(z.x[2]+z.x[3]-rat(1))-nu*(e.t[0]+divi(e.t[1],2)-rat(1,6));
 for(int i=6;i<9;i++)low=low+w[i]*e.t[i];
 for(int i=0;i<count;i++){
  low=low+w[i]*RR(clip(e.t[i]));
  if(low.l>threshold.h)return true;
 }
 if(z.depth<10)return false;
 R p[4],h[4];for(int j=0;j<4;j++){p[j]=R((z.x[j].l+z.x[j].h)/2);h[j]=absr(z.x[j]-p[j]);}
 auto c=geometry(p,true);
 R f=lam*(p[2]+p[3]-rat(1))+nu*rat(1,6);
 R g[4]{};
 R d[9]={times(h[0],2),times(h[1],2),h[0]+h[2],h[0]+h[1]+h[3],h[0]+h[1]+h[3],h[1]+h[2]+h[3],h[2]+h[3],h[0]+h[3],h[1]};
 for(int i=0;i<9;i++){
  if(i>=count&&i<6)continue;
  R slope(0),val(0),t=c.t[i];
  if(i<count){
   if(t.l < -S||t.h>cap.h)return false;
   val=RR(t)*w[i];
   slope=(tail?fd(t):Rd(t))*w[i];
   if(!tail&&e.t[i].l<rat(175,1000).h){
    R m=absr(clip(e.t[i])-t);
    // Hermite remainder is convex for t >= upper double node
    R loss=C[2]+C[3]*(times(t,2)+R(clip(e.t[i]).h));
    if(loss.h>0)val=val-w[i]*square(m)*R(loss.h);
   }
   if(i==0||i==1){val=val-nu*w[i]*t;slope=slope-nu*w[i];}
  }else{val=w[i]*t;slope=w[i];}
  // The mixed inclination derivatives of dot products have modulus <= 1.
  f=f+val-divi(absr(slope)*square(PI*d[i]),2);
  for(int j=0;j<4;j++)g[j]=g[j]+slope*c.g[i][j];
 }
 for(int j=0;j<4;j++)f=f-absr(g[j]*PI+(j>=2?lam:R(0)))*h[j];
 return f.l>threshold.h;
}
bool side(bool shortside,R target){
 vector<Box> st;
 R a(rat(14,100).l,rat(1,2).h);
 st.push_back({{R(a.l,shortside?rat(35,100).h:a.h),a,R(0,S),R(0,S)},0});
 I nodes=0; int depth=0;
 while(!st.empty()){
  Box z=st.back();st.pop_back();nodes++;depth=max(depth,z.depth);
  if(certify(z,target))continue;
  if(z.depth>=76||nodes>1500000){
   cerr<<"OPEN "<<n<<" nodes "<<nodes<<" depth "<<z.depth<<" target "<<(double)target.h/S<<" coords ";for(auto r:z.x)cerr<<(double)r.l/S<<".."<<(double)r.h/S<<" ";cerr<<endl;return false;
  }
  I best=-1;int j=-1;
  for(int i=0;i<4;i++){I score=(z.x[i].h-z.x[i].l)*(i<2?3:2);if(score>best){best=score;j=i;}}
  I m=(z.x[j].l+z.x[j].h)/2;
  z.depth++;auto y=z;y.x[j].l=m;z.x[j].h=m;
  st.push_back(y);st.push_back(z);
 }
 cout<<"PASS "<<n<<" "<<shortside<<" nodes "<<nodes<<" depth "<<depth<<endl;return true;
}
bool run(int *p){
 n=p[0];tail=n>=24;cap=tail?rat(46,100):rat(605,1000);
 lam=rat(p[1],10000);mu=rat(p[2],10000);nu=rat(p[3],10000);single=rat(p[4],10000);
 if(!tail){prep(n,-800,175);
  goal=times(threshold,4)+square(mu)/times(C[1],2)+square(nu)/times(C[2],3);
 }else goal=rat(p[5],10000);
 // Fixed-to-fixed edge.
 for(int i=0;i<2000;i++){
  R t(rat(i,2000).l,rat(i+1,2000).h),v=cosine(t);if(v.l>cap.h)continue;
  if((RR(clip(v))+lam*t).l<=single.h){cerr<<"OPEN FF "<<n<<" "<<i<<endl;return false;}
 }
 R delta=rat(p[6],10000);
 if(tail&& !side(true,divi(goal-single,2)+delta))return false;
 return side(false,divi(goal-single,2)-delta);
}
int main(){init();assert(cosine(rat(28,100)).l>rat(605,1000).h);assert(-cosine(rat(70,100)).l>rat(57,100).h);
 int par[][7]={
{4,4878,234,689,1984,0,0},
{5,13500,411,1838,5514,0,0},
{6,19440,-646,2332,8017,0,0},
{7,26460,-2191,2881,10946,0,0},
{8,34560,-4202,3563,14323,0,0},
{9,43740,-6344,4355,18182,0,0},
{10,54000,-6812,4776,22504,0,0},
{11,65340,-6942,5266,27254,0,0},
{12,77760,-6821,5882,32423,0,0},
{13,91260,-6526,6664,38004,0,0},
{14,105840,-6115,7643,43994,0,0},
{15,121500,-5633,8836,50393,0,0},
{16,138240,-5114,10255,57204,0,0},
{17,156060,-4584,11903,64433,0,0},
{18,174960,-4062,13782,72089,0,0},
{19,194940,-3560,15890,80183,0,0},
{20,216000,-3088,18220,88730,0,0},
{21,227833,-2876,18690,93585,0,0},
{22,234721,-2759,18228,96443,0,0},
{23,240810,-2635,17688,98973,0,0},
 {24,408000,0,0,169100,97000,23500},
 {40,680000,0,0,275000,104000,36000},
 {80,1360000,0,0,540000,122000,66000}};
 assert(ref(24).h<rat(82,10).l);assert(power(rat(1095,1000),24).l>rat(82,10).h);
 bool ok=true;for(auto &p:par)ok=run(p)&&ok;
 if(!ok)return 1;cout<<"PASS"<<endl;}
