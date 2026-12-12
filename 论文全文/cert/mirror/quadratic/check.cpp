// Proof of the high-b region for reflections with two fixed points.
// Build: g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math check.cpp -o check
#include <iostream>
#include <array>
#include <algorithm>
#include <cmath>
#include <cassert>
#include <cfenv>
#include <limits>
#ifdef __FAST_MATH__
#error Disable fast-math
#endif
#ifdef NDEBUG
#error Assertions are part of the certificate
#endif
using namespace std;
static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits==53);
constexpr double eps=0x1p-40;
struct I{
 double v,r;
 I(double a=0,double b=0):v(a),r(b){}
 bool zero()const{return v==0 && r==0;}
 double l()const{return (v-r)-eps*(1+abs(v)+r);}
 double h()const{return (v+r)+eps*(1+abs(v)+r);}
 double m()const{return (abs(v)+r)+eps*(1+abs(v)+r);}
};
I mm(double l,double h){
 assert(-1e80<l&&l<=h&&h<1e80);
 return I((l+h)*.5,(h-l)*.5+eps*(1+abs(l)+abs(h)));
}
I operator+(I x,I y){
 if(x.zero()) return y;
 if(y.zero()) return x;
 return I(x.v+y.v,x.r+y.r+eps*(1+abs(x.v)+abs(y.v)+x.r+y.r));
}
I operator-(I x){return I(-x.v,x.r);}
I operator-(I x,I y){return x+(-y);}
I operator*(I x,I y){
 if(x.zero()||y.zero())return 0.;
 double a=abs(x.v),b=abs(y.v);
 return I(x.v*y.v,a*y.r+b*x.r+x.r*y.r+eps*(1+(a+x.r)*(b+y.r)));
}
I iv(I x){assert(x.l()>0);return mm(1/x.h(),1/x.l());}
I operator/(I x,I y){return x*iv(y);}
I root(I x){assert(x.l()>.1);return mm(sqrt(x.l()),sqrt(x.h()));}
I sq(I x){double t=max(0.,abs(x.v)-x.r);return mm(t*t,x.m()*x.m());}
using V=array<I,6>;
V operator*(I x,V y){for(auto &z:y)z=x*z;return y;}
V operator+(V x,V y){for(int i=0;i<6;i++)x[i]=x[i]+y[i];return x;}
V operator-(V x,V y){for(int i=0;i<6;i++)x[i]=x[i]-y[i];return x;}
double powi(double a,int n){
 assert(a>0 && a<2 && n>0 && n<130);
 double s=1;while(n){if(n&1)s*=a;a*=a;n/=2;}return s;
}
double rem(double a,int n){
 a=clamp(a,0.,1.);
 double y=1;
 for(int j=2;j<n;j++)y=a*y+j;
 return y/n;
}
using Box=array<I,7>;
long long single=0,support=0,matrices=0,tail=0,geom=0;
struct Prove {
 double j0[10]; double rh[4],va[4],v,beta;
 V F[21],box; I pos[21],raw[21],q;I G;
 bool setup(Box o) {
  auto [b,x,y,z,h,d,k]=o;
  I p=b+y,c=p+x,a=p-x,s=root(1-sq(c)),r=root(1-sq(a)-sq(h));
  I m0=root(.5*(1-sq(b))),m=m0+z,mm=z*(m0+m),iz=b*d+m*k;
  I e=.5*(1-sq(b))-mm-sq(k)-sq(d);
  I u0=root(e+2*iz),u1=root(e-2*iz),u=.5*(u0+u1),de=iz/u;
  u=root(e-sq(de)); de=iz/u;
  I tu1=2*(mm+sq(k)+sq(d))+sq(b),tu2=sq(b)-2*(mm+sq(d)+sq(de));
  I tu0=sq(p)-sq(x);
  I rt(sqrt(.5),1e-15),L,l;
  I dif=(sq(h)-4*p*x)/(2*(s+r)),yt=rt*(2*mm+sq(k)+sq(d)+sq(de))/(m+u);
  L=root(1-sq(p)-sq(x)-.5*sq(h)-sq(dif));
  l=root(1-sq(b)-sq(d)-sq(k)-sq(de)-sq(yt));
  // Formal coordinates (x,y,V,h,Z,k). The coefficients remain functions on the box.
  V X{1},Y{0,1},M{0,0,1},H{0,0,0,1},J{0,0,0,0,1},K{0,0,0,0,0,1};
  V D=iv(b)*(J-m*K),Delta=iv(u)*J;
  V R=iv(4*L)*(h*H-4*p*X);
  V T=.5*iv(l)*(M-d*D);
  V Sl=iv(L+l)*((-p-b)*Y-x*X-.5*h*H+k*K+d*D+de*Delta+(-dif)*R+yt*T);
  V W=(-2*p)*X+M-d*D+h*H+k*K-de*Delta;
  V JJ=a*H+(2*m/b)*J+(2*(sq(b)-sq(m))/b)*K;
  V Q=.5*((p+b)*Y-x*X-k*K+de*Delta);
  V Z0=rt*(L*T+l*R),V0=(-b)*X+.5*k*H;
  I ca=1+(y+x)/b,aa=1+(y-x)/b;
  V af[21]={X,Y,H,D,K,Delta,H+K,Sl,R-T,W,JJ,H-2*K,Q,M,s*H,J,4*p*X-h*H,V0+Z0,V0-Z0,ca*J-(s+ca*m)*K,(aa+r/u)*J+m*H-aa*m*K};
  copy(af,af+21,F);
  I ww=-2*p*x+2*mm+sq(d)+sq(h)+2*sq(k),jj=a*h+2*b*k+2*m*d;
  I qq=sq(ww)+sq(jj)+.5*sq(h-2*k)+2*sq(y);
  G=.5*(sq(p)+sq(x)+sq(b)+sq(d));
  // Candidate beta is used only after verifying the quadratic inequality.
  double gap=1./3-G.l()+1e-10;
  beta=min(1.45,.999999/(12*(gap+sqrt(gap*gap+qq.h()/12))+1e-9));
  assert(qq.h()>0);
  beta=min(beta,max(.01,(G.l()-.300)/qq.h()));
  assert(beta>0&&beta<1.5);
  assert((24*beta*(I(1./3,1e-15)-G)+12*beta*beta*qq).h()<.99999999);
  q=G-beta*qq;
  v=min(.325,q.l())-1.e-10;
  if(tu0.l()+abs((s*h).v)-(s*h).r>.370001||tu1.l()+4*(abs(iz.v)-iz.r)>.370001||tu2.l()>.370001){v=1;return true;}
  if((c-b).l()>.08001||(c-b).h()<-.08001||(a-b).l()>.08001||(a-b).h()<-.08001){v=1;return true;}
  if(v<.266)return false;
  double vh=min(1./3,q.h())+1.e-10;
  rh[0]=1+vh;
  rh[1]=2*vh;
  rh[2]=(1+rt.h())*(1-v);
  rh[3]=(1-rt.l())*(1-v);
  va[0]=1+min({tu0.l()-(s*h).m(),tu1.l()-4*iz.m(),tu2.l()});
  va[1]=2*min({sq(c).l(),sq(a).l(),sq(b).l()});
  va[2]=1+min((m*s-b*c).l()-(c*d-s*k).m(),(r*u-a*b-h*k).l()-(a*d+m*h+r*de).m());
  va[3]=1+min((-m*s-b*c).l()-(c*d+s*k).m(),(-r*u-a*b-h*k).l()-(a*d+m*h-r*de).m());
  
  I mu=.5*(tu0+sq(b)+sq(k)-sq(de));
  I tc=rt*(L*l+dif*yt)-b*p-.5*h*k;
  j0[0]=mu.l();j0[1]=(sq(b)+sq(k)-sq(de)).l();j0[2]=tu0.l();j0[3]=tu1.l();
  j0[4]=((sq(c)+sq(a)+sq(h))-1).l();
  j0[5]=tc.l();j0[6]=(m*s-b*c).l();j0[7]=(r*u-a*b-h*k).l();
  for(int j=0;j<21;j++){
   V f=F[j]; I a=f[0]*x+f[1]*y+f[2]*(2*mm+2*sq(d)+sq(k)+sq(de))+f[3]*h+f[4]*iz+f[5]*k;
   switch(j){
    case 3:a=d;break;case 5:a=de;break;case 9:a=ww;break;case 10:a=jj;break;
    case 19:a=c*d-s*k;break;case 20:a=(p-x)*d+m*h+r*de;break;
   }
   pos[j]=sq(a);raw[j]=a;
  }
  box={x,y,2*mm+2*sq(d)+sq(k)+sq(de),h,iz,k};return true;
 }
 bool step(int n,int N,int mode=-1){
  double vl=v,vh=rh[0]-1;
  double rt=sqrt(.5),A=1+rt,D=1-rt;
  double bl=powi(2*vl/(1+vl),min(N,119)-1),bh=powi(2*vh/(1+vh),n-1);
  double cl=powi(A*(1-vh)/(1+vh),min(N,119)-1),ch=powi(A*(1-vl)/(1+vl),n-1);
  double dh=powi(D*(1-vl)/(1+vl),n-1)+1e-10;
  bl=max(0.,bl-1e-10);cl=max(0.,cl-1e-10);bh+=1e-10;ch+=1e-10;
  if(N>500)bl=cl=0;
  
  // For a fixed degree range the bound is affine in two power ratios.
  if(mode>=0){if(mode&1)bl=bh;else bh=bl; if(mode&2)cl=ch;else ch=cl;}
  double qa=rem(va[0]/rh[0]-1e-12,n)/rh[0],qb=rem(va[1]/rh[1]-1e-12,n)*bl/rh[1],qc=rem(va[2]/rh[2]-1e-12,n)*cl/rh[2];
  double sl=1+bl-A*ch-D*dh;
  double gl=cl,gu=ch+dh,mu=rt*ch,bt=sl*beta;
  if(sl<.0001&&q.h()>.32499999)return false;
  double P[21]={-1+.5*cl,2*bt+.5*gl,.25*(bl+(1-rt)*gl),-.5*(1+bh-cl),.5+.5*bl+(.75-.5*A)*ch,
    -.5+.5*bl-.5*rt*ch,-.25*gu,-.5*mu,-.5*mu,bt,bt,.5*bt,qa,.5*qa,.5*qa,4*qa,
    .25*qb,qc,0,.5*qc,.5*qc};
  // Symmetric split of each group around its own mean for degrees 5-9.
  if(n<10){
   double div=1+vh;
   int J[8]={12,13,14,15,16,17,19,20};
   for(int i=0;i<8;i++){
    assert(j0[i]>-.99);double al= .5*(n-1)*powi((1+j0[i])/div,n-2)/div;
    double factor[]={1.,.5,.5,4.,.25,1.,.5,.5};
    if(N>n)al=min(al,.5*(N-1)*powi((1+j0[i])/div,N-2)/div);P[J[i]]=factor[i]*al;
   }
  }
  // Three independent lower bounds for the same quadratic expression.
  I L=0;
  for(int j=0;j<21;j++){assert(abs(P[j])<300);P[j]-=1e-7;L=L+P[j]*pos[j];}
  if(L.l()>1e-8){++single;return true;}
  I off=0,cost=0;V g{};
  for(int j=0;j<21;j++){
    double a=raw[j].v;
    if(P[j]>=0)a=copysign(max(0.,abs(a)-raw[j].r*.6),a);
    off=off-P[j]*sq(I(a));if(P[j]<0)off=off+P[j]*sq(I(raw[j].r));
    g=g+(I(2*P[j])*a)*F[j];
  }
  for(int i=0;i<6;i++)cost=cost+g[i]*box[i];
  if((off+cost).l()>1e-8){++support;return true;}
  I mat[6][6];
  for(int j=0;j<21;j++)for(int a=0;a<6;a++)if(!F[j][a].zero())
   for(int b=0;b<=a;b++)if(!F[j][b].zero())mat[a][b]=mat[a][b]+P[j]*F[j][a]*F[j][b];
  for(int i=0;i<6;i++){
   for(int a=i;a<6;a++)for(int b=i;b<=a;b++)assert(mat[a][b].m()<1e25);
   if(mat[i][i].l()<1e-5){if(mode==-1) return step(n,N,0)&&step(n,N,1)&&step(n,N,2)&&step(n,N,3);return false;}
   for(int a=i+1;a<6;a++)for(int b=i+1;b<=a;b++)mat[a][b]=mat[a][b]-mat[a][i]*mat[b][i]/mat[i][i];
  }
  ++matrices;return true;
 }
 int solve(Box b){
  if(!setup(b))return -1;
  if(v==1){++geom;return 0;}
  // N=1000 is a sentinel for the whole infinite tail, not a truncation.
  for(int n=5;;){
   int N=n<10?9:(n==119?1000:min(118,n*2));
   if(!step(n,N)){
    if(N==1000||n==N)return n;
    for(int j=n;j<=N;j++)if(!step(j,j))return j;
   }
   if(N==1000){assert(n==119);++tail;return 0;}
   n=N+1;
  }
 }
};
long long nodes=0,leaves=0;
int deep=0;
void go(Box b,int dep){
 ++nodes;deep=max(deep,dep);
 assert(nodes<3000000&&dep<48);
 Prove p;int k=p.solve(b);
 if(!k){++leaves;return;}
 double w[]={4,.7,3,1,.2,.25,.4};int i=0;
 for(int j=1;j<7;j++)if(b[j].r*w[j]>b[i].r*w[i])i=j;
 double c=b[i].v,h=b[i].r*.5;
 b[i]=I(c-h,h+eps);go(b,dep+1);
 b[i]=I(c+h,h+eps);go(b,dep+1);
}
int main(){
 assert(fegetround()==FE_TONEAREST);
 Box o={I(.5885,.02550000001),I(0,.03000000001),I(0,.02000000001),
  I(0,.02000000001),I(.01,.01000000001),I(0,.02000000001),I(0,.02000000001)};
 go(o,0);
 assert(2*leaves==nodes+1&&tail+geom==leaves);
 cout<<"Accepted tests: termwise "<<single<<" affine "<<support<<" matrix "<<matrices<<endl;
 cout<<"Leaves: geometric "<<geom<<" all powers "<<tail<<endl;
 cout<<"PASS nodes "<<nodes<<" leaves "<<leaves<<" depth "<<deep<<endl;
}
