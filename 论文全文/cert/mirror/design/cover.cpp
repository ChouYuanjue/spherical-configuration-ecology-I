// Eight-point spherical 2-designs, no symmetry hypothesis.
// g++ -std=c++17 -O3 -fno-fast-math -ffp-contract=off cover.cpp -o check
// The program returns failure on an unresolved box, guard violation or
// malformed subdivision data. All endpoints are inclusive.
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <cmath>
#include <algorithm>
using namespace std;
// Inclusive fixed point intervals. All stored endpoints have denominator D0.
using Z64=long long;
using Z128=__int128;
constexpr Z64 D0=1LL<<26,limit=1LL<<42;
#define require(b) do{if(!(b)){fprintf(stderr,"guard failure at %d\n", __LINE__);abort();}}while(0)
struct I{
 Z64 l,r;
 I(Z64 a=0):l(a*D0),r(a*D0){require(a>=-65536&&a<=65536);}
 I(Z64 a,Z64 b):l(a),r(b){require(-limit<=a&&a<=b&&b<=limit);}
 bool restrictTo(Z64 a,Z64 b){return a<=b&&cut({a,b});}
 bool cut(I b){l=max(l,b.l);r=min(r,b.r);return l<=r;}
 bool zero()const{return l<=0&&r>=0;}
 Z64 wid()const{return r-l;}
};
inline I pt(Z64 z){return {z,z};}
inline Z64 down(Z128 a){
 require(-Z128(limit)*D0<=a&&a<=Z128(limit)*D0);
 return a<0?-Z64((-a+D0-1)/D0):Z64(a/D0);
}
inline I operator-(I a){return {-a.r,-a.l};}
inline I operator+(I a,I b){return {a.l+b.l,a.r+b.r};}
inline I operator-(I a,I b){return {a.l-b.r,a.r-b.l};}
inline I operator*(I a,I b){
 Z128 u=Z128(a.l)*b.l,v=Z128(a.l)*b.r,w=Z128(a.r)*b.l,z=Z128(a.r)*b.r;
 return {down(min(min(u,v),min(w,z))),-down(-max(max(u,v),max(w,z)))};
}
inline I operator/(I a,I b){
 require(b.l>0);
 return a*I(D0*D0/b.r,(D0*D0+b.l-1)/b.l);
}
inline Z64 ab(I a){return max(-a.l,a.r);}
inline Z64 ma(I a){return max(max(a.l,-a.r),0LL);}
inline I sq(I a){return {down(Z128(ma(a))*ma(a)),-down(-Z128(ab(a))*ab(a))};}
inline Z64 isq(Z64 n){
 n=max(0LL,n);
 Z128 p=Z128(n)*D0;
 Z64 v=Z64(sqrt(double(p)));
 require(0<=v&&v<=limit);
 while(Z128(v)*v>p)--v;
 while(Z128(v+1)*(v+1)<=p)++v;
 require(Z128(v)*v<=p && p<Z128(v+1)*(v+1));
 return v;
}
inline I rt(I a){
 Z64 b=isq(a.r);
 return {isq(a.l),b+(Z128(b)*b<Z128(a.r)*D0)};
}
const I half=pt(D0/2),quarter=pt(D0/4),eighth=pt(D0/8);
struct Lay{
 I g,f,b,c,a,U,V,W,L;
 I Aiso,Qz,R[3][3],q[3],rv[3],p[3],T,D,P,R2,A[3];
 bool check(I d,I H,I l){
  Qz={0,D0};for(int k=0;k<2;k++){
   if(!f.cut(d+W-g)||!g.cut(d+W-f)||!W.cut(f+g-d))return false;
   if(!g.restrictTo(2*b.l,f.r)||!f.restrictTo(max(g.l,2*ma(c)),((1+2*d-g)*half).r))return false;
   U=1+d-g;V=1+d-f;if(!V.cut(1-W+g))return false;
   if(!W.restrictTo((sq(a)/H).l,V.r))return false;
   if(!g.cut(d+W-f)||!f.cut(d+W-g))return false;
   if(!a.cut({0,min(((1+d-W)*half).r,rt(W*H).r)})||!b.cut({0,(g.r+1)/2})||!c.cut({-(f.r+1)/2,(f.r+1)/2}))return false;
   L=sq(a)+sq(b)+sq(c);if(!L.cut(l))return false;
   if(!a.cut(rt(L-sq(b)-sq(c)))||!b.cut(rt(L-sq(a)-sq(c))))return false;
   I tmp=rt(L-sq(a)-sq(b));if(!c.cut(c.l>=0?tmp:(c.r<=0?-tmp:I(-tmp.r,tmp.r))))return false;
   I a2=sq(a),b2=sq(b),c2=sq(c),S=U*V-a2,Q=H*W-a2;
   I N=(H*U+V*W+2*a2)*b2+(H*V+U*W+2*a2)*c2+6*a*b*c-sq(b2-c2);
   if(!N.cut(S*Q))return false;
   I bi=b2+c2;if(!bi.cut(L-a2))return false;
   I Q0=H*W-L;
   I M0=(U*(f-2*d)+V*W+3*a2)*b2+(V*(g-2*d)+U*W+3*a2)*c2+6*a*b*c-sq(b2-c2);
   if(!M0.cut(N-S*bi)||!M0.cut(Q0*S))return false;
   if(S.l>D0/128){
    if(!Q0.cut(M0/S)||!W.cut((Q0+L)/H)||!L.cut(H*W-Q0))return false;
   }
   if(S.l>D0/128){
    if(!Q.cut(N/S)||!Qz.cut(Q)||!W.cut((Q+a2)/H)||!a.cut(rt(H*W-Q)))return false;
    if(!g.cut(d+W-f)||!f.cut(d+W-g))return false;
   }
  }
  A[0]=U;A[1]=V;A[2]=W;rv[0]=b;rv[1]=c;rv[2]=a;
  for(int i=0;i<3;i++){
   int j=(i+1)%3,k=(i+2)%3;
   R[i][i]=A[i]-sq(rv[i])/H;
   if(!R[i][i].cut({0,2*D0}))return false;
   R[i][j]=R[j][i]=-rv[k]-rv[i]*rv[j]/H;
   p[i]=(A[i]-L/H)*rv[i]-2*rv[j]*rv[k];
   q[i]=1-sq(1-A[i])-L-sq(rv[i]);
   if(q[i].r<0)return false;
  }
  if(!R[2][2].cut(Qz/H))return false;
  T=2+d-L/H;
  P=(U-L/H)*sq(b)+(V-L/H)*sq(c)+(W-L/H)*sq(a)-6*a*b*c;
  I B2=sq(b)+sq(c); if(!B2.cut(L-sq(a)))return false;
  I p0=(W-L/H)*L+(V-W)*B2+(f-g)*sq(b)-6*a*b*c;
  if(!P.cut(p0)||!P.cut({0, (2*L).r}))return false;
  R2=sq(p[0])+sq(p[1])+sq(p[2]);
  I x=R[0][0],y=R[1][1],z=R[2][2],j=R[1][2],k=R[2][0],o=R[0][1];
  I delta=f-g+(sq(c)-sq(b))/H;
  D=sq(delta)+4*sq(o)+sq(z)+4*(sq(j)+sq(k))-2*(T-z)*z;
  if(!D.cut({0,4*D0}))return false;
  Aiso=x*(delta-z)+2*(sq(o)+sq(k));
  return true;
 }
};
struct Box{I d;Lay x,y;};
I Ecost(Lay &p,I d){
  I Z=(2+d)/3-p.W,r=p.f-p.g;
  return 3*half*sq(Z)+half*sq(r);
}
bool block(Lay &x,Lay &y,I H){
 I cr=2*H-half*(x.U+y.U);
 if(cr.r<0)return false;
 I a=2*H-1-( (1-H)*2-x.W-y.W)*quarter;
 I up=4*sq(a)+quarter*(sq(x.f-x.g)+sq(y.f-y.g));
 // Upper-left 2 by 2 block: sum of the first two rows minus at most column 3.
 for(Lay *p:{&x,&y}){
  Lay &b=p==&x?y:x;
  I l=1-H;
  I e=2-half*(sq(l-p->W)+sq(p->f-p->g))-3*p->L+sq(p->a)-b.q[2];
  if(e.l>up.r)return false;
 }
 return true;
}
bool cmom(Box &v){
 auto &x=v.x;auto &y=v.y;
 I d=v.d,H=1-d,s=2+d;
 I E=0,C=0;
 for(Lay *p:{&x,&y}){
  I Z=s/3-p->W,r=p->f-p->g;
  E=E+3*half*sq(Z)+half*sq(r);
  C=C+3*quarter*Z*(sq(r)-sq(Z));
 }
 I G=8*(254+d*(-1347+d*(3400*d-3090)))/225;
 return (G+(I(41)/5-4*d)*E-8*C).r>=0;
}
struct Basis{
 I X[3],Y[3],mx,my,px,py;
 bool init(Lay &l){
  I t=rt(l.R[0][0]);
  if(t.l<D0/128)return false;
  X[0]=t;Y[0]=0;X[1]=l.R[0][1]/t;X[2]=l.R[0][2]/t;
  Y[1]=rt(l.R[1][1]-sq(X[1])); if(Y[1].l<D0/128)return false;
  Y[2]=(l.R[1][2]-X[1]*X[2])/Y[1];
  mx=l.Aiso/l.R[0][0];my=2*(X[1]*Y[1]+X[2]*Y[2]);
  px=l.p[0]/t;py=Y[1]*l.c+Y[2]*l.a;
  return true;
 }
};
bool phase(Lay &x,Lay &y,I H){
 Basis a,b;if(!a.init(x)||!b.init(y))return true;
 I cr=2*H-half*(x.U+y.U);if(cr.r<0)return false;
 I Z=cr+pt(ab(x.b*y.b/H));
 I cm=Z/(a.X[0]*b.X[0]);if(cm.r<0)return false;cm.r=min(cm.r,D0);
 for(int e:{1,-1})for(int sign:{-1,1}) {
   I c(0,cm.r),s=rt(1-sq(c));
   auto proj=[&](I A,I B,I l){ 
    A=sign*A;
    if(A.l>(D0/256)&&!c.cut((l-B*s)/A))return false;
    if(A.r<-(D0/256)&&!c.cut((-l+B*s)/(-A)))return false;
    if(!s.cut(rt(1-sq(c))))return false;
    if(B.l>(D0/256)&&!s.cut((l-A*c)/B))return false;
    if(B.r<-(D0/256)&&!s.cut((-l+A*c)/(-B)))return false;
    return c.cut(rt(1-sq(s)));
   };
   if(!proj(a.mx+b.mx,a.my-e*b.my,0)||!proj(a.my+e*b.my,b.mx-a.mx,0))continue;
   bool pass=true;
   for(int i=0;i<2&&pass;i++)for(int j=0;j<2;j++)if(i||j){
    I A=a.X[i]*b.X[j]+e*a.Y[i]*b.Y[j],B=a.Y[i]*b.X[j]-e*a.X[i]*b.Y[j];
    Z64 z=(2*H-half*(x.A[i]+y.A[j])+pt(ab(x.rv[i]*y.rv[j]/H))).r;
    if(z<0||!proj(A,B,{-z,z})){pass=false;break;}
   }
   if(!pass)continue;
   for(int k:{-1,1}){
    I C=c,S=s;
    auto apply=[&](I A,I B,I u){
      A=sign*k*A; B=k*B;
      if((A*C+B*S).l>u.r)return false;
      if(ma(A)>(D0/256)){
        I v=(u-B*S);
        if(A.l>0) C.r=min(C.r,(v/A).r);
        else C.l=max(C.l,((-v)/(-A)).l);
        if(C.r<C.l||!S.cut(rt(1-sq(C))))return false;
      }
      if(ma(B)>(D0/256)){
        I v=(u-A*C);
        if(B.l>0) S.r=min(S.r,(v/B).r);
        else S.l=max(S.l,((-v)/(-B)).l);
        if(S.r<S.l||!C.cut(rt(1-sq(S))))return false;
      }
      return true;
    };
    I cp=sign*C*k,sp=k*S;
    if(!(a.px-cp*b.px+e*sp*b.py).zero()||!(a.py-sp*b.px-e*cp*b.py).zero())continue;
    bool valid=true;
    for(int i=0;i<2&&valid;i++)for(int j=0;j<2;j++) {
      I A=a.X[i]*b.X[j]+e*a.Y[i]*b.Y[j],B=a.Y[i]*b.X[j]-e*a.X[i]*b.Y[j];
      I K=A*cp+B*sp-x.rv[i]*y.rv[j]/H;
      if(ma(K)>(2*H-half*(x.A[i]+y.A[j])).r){valid=false;break;}
    }

    if(!valid)continue;
    // cross vertex
    for(int ii:{-1,1})for(int jj:{-1,1}){
      if(!valid)break;
      I xx=ii*a.X[0]+jj*a.X[1]+(ii*jj)*a.X[2], yy=jj*a.Y[1]+(ii*jj)*a.Y[2];
      I z=H+ii*x.b+jj*x.c+(ii*jj)*x.a;
      for(int rr:{-1,1})for(int tt:{-1,1}){
        I XX=rr*b.X[0]+tt*b.X[1]+(rr*tt)*b.X[2],YY=tt*b.Y[1]+(rr*tt)*b.Y[2];
        I zz=H+rr*y.b+tt*y.c+(rr*tt)*y.a;
        I A=xx*XX+e*yy*YY,B=yy*XX-e*xx*YY;
        if(!apply(A,B,1+z*zz/H)||!apply(-A,-B,4*(z+zz)-3-z*zz/H)){valid=false;break;}
      }
    }
    if(valid)return true;
   }
 }
 return false;
}
bool chk(Box &v,int rounds,bool split=false){
 auto &x=v.x;auto &y=v.y;I d=v.d,H=1-d;
 I L=2*d*H;
 
 x.L={0,(half*L).r};y.L={ (half*L).l,L.r};
 for(int run=0;run<rounds;run++){
 if(!x.check(d,H,x.L))return false;
 if(!y.L.cut(L-x.L)||!y.check(d,H,y.L))return false;
 if(!x.L.cut(L-y.L)||!x.D.cut(y.D)||!x.P.cut(y.P)||!(x.R2+y.R2-2*x.P).zero())return false;
 I X=Ecost(x,d),Y=Ecost(y,d);
 if(X.r<Y.l)return false;
 I dH=d*H;
 I gap=eighth*(X-Y);
 if(!gap.cut({0,D0}))return false;
 if(!x.L.cut(dH-gap)||!y.L.cut(dH+gap))return false;
 I T=2+d;
 I P=x.P;
 I dd=x.D;
 for(Lay *p:{&x,&y}){
  I l=p->L/H;
  I ef=(p==&x?X:Y);
  I z=2*ef-sq(T)/3+4*p->L+(2*T-3*l)*l;
  if(!dd.cut(z-4*P/H)||!P.cut((z-dd)*H*quarter))return false;
  I cc=rt(dd);
  if(!p->R2.cut(half*I((p->T-cc).l,(p->T+cc).r)*P))return false;
  I test=p->R2*2-(p->T*P);
  if(ma(test)>(P*cc).r)return false;
 }
 
 for(Lay *p:{&x,&y}){
 I r=p->f-p->g; if(!r.cut({0,D0}))return false;
 I e=((p==&x?Y:X)+8*(dH-p->L)); // E_x-E_y=8*(dH-Lx)
 if(!e.cut(p==&x?X:Y))return false;
 I t=rt((e-half*sq(r))*2/3);
 if(!p->W.cut((2+d)/3-t))return false;
 if(!r.cut(rt(2*e-3*sq((2+d)/3-p->W))))return false;
 if(!p->g.cut(half*(d+p->W-r))||!p->f.cut(half*(d+p->W+r)))return false;
 I delta=sq(1-4*d)/3+e+4*(dH-p->L);
 if(delta.r<0)return false;
 if(!p->b.cut(rt(quarter*(sq(p->g)-I(0,delta.r))))||!p->a.cut(rt(quarter*(sq(1+d-p->W)-I(0,delta.r)))))return false;
 I c=rt(quarter*(sq(p->f)-I(0,delta.r)));
 if(!p->c.cut(p->c.l>=0?c:(p->c.r<=0?-c:I(-c.r,c.r))))return false;
 }
 }
 if(split)return true;
 I dx=pt(max(max(x.a.l,x.b.l),max(ma(x.c),(x.a+x.b-x.c).l)));
 I dy=pt(max(max(y.a.l,y.b.l),max(ma(y.c),(y.a+y.b-y.c).l)));
 if((dx+dy+half-2*H).l>0)return false;
 
 if(!cmom(v))return false;
 if(!block(x,y,H))return false;
 if(!phase(x,y,H))return false;
 return true;
}
long long nodes;
int depth;
FILE *fd=nullptr;
bool replay=false;
unsigned acc=0,pos=0;
long long cnt[4]={};
void record(unsigned v){
 ++cnt[v];
 if(fd){
  acc|=v<<pos;pos+=2;
  if(pos==8){require(putc(acc,fd)!=EOF);pos=acc=0;}
 }
}
int fetch(){
 if(!pos){int b=getc(fd);require(b!=EOF);acc=b;}
 unsigned t=acc&3;acc>>=2;pos=(pos+2)%8;++cnt[t];return t;
}

void go(Box v,int level){
 ++nodes;depth=max(level,depth);
 if(replay){
  int t=fetch();
  if(t){require(!chk(v,t));return;}
  require(chk(v,3,true)); // no exclusion test is required on a split
 }else{
  Box orig=v;
  if(!chk(v,3)){
   int n=1;
   for(;n<3;++n){Box b=orig;if(!chk(b,n))break;}
   record(n);return;
  }
  record(0);
 }
 I *p[]={&v.d,&v.x.g,&v.x.W,&v.x.b,&v.x.c,&v.x.a,
              &v.y.g,&v.y.W,&v.y.b,&v.y.c,&v.y.a};
 int k=-1;Z64 w=0;
 constexpr int weights[]={8,8,3,7,7,4,8,3,7,7,4};
 for(int i=0;i<11;i++){
  Z64 s=p[i]->wid()*weights[i];
  if(s>w){w=s;k=i;}
 }
 if(k<0||level>=100){
  fputs("unresolved box\n",stderr);exit(EXIT_FAILURE);
 }
 I &q=*p[k];Z64 b=q.r,m=q.l+(b-q.l)/2;
 require(q.l<m&&m<b);
 q.r=m;go(v,level+1);q.l=m;q.r=b;go(v,level+1);
}
int main(int argc,char **argv){
 if(argc!=1){
  require(argc==3);replay=!strcmp(argv[1],"--check");
  require(replay||!strcmp(argv[1],"--emit"));
  fd=fopen(argv[2],replay?"rb":"wb");require(fd);
 }

 long long total=0;
#ifdef CHECK_NEAR
 constexpr int first=1,last=5;
#else
 constexpr int first=5,last=25;
#endif
 for(int n=first;n<last;++n){
  Box v;v.d={D0*n/100,(D0*(n+1)+99)/100};
  v.x.W={0,3*D0/4};v.x.g={0,D0/2};v.x.f={0,3*D0/4};
  v.x.b={0,D0/4};v.x.c={-3*D0/8,3*D0/8};v.x.a={0,5*D0/8};v.y=v.x;
  nodes=0;depth=0;go(v,0);total+=nodes;
  printf("100d in [%2d,%2d]  nodes %8lld  max depth %2d  OK\n",n,n+1,nodes,depth);
  fflush(stdout);
 }
 if(fd){
  if(replay){require(acc==0&&getc(fd)==EOF&&feof(fd)&&!ferror(fd));}
  else if(pos)require(putc(acc,fd)!=EOF);
  require(!fclose(fd));
 }
 require(cnt[0]+last-first==cnt[1]+cnt[2]+cnt[3]);
 printf("Splits %lld leaves by number of rounds %lld %lld %lld\n",cnt[0],cnt[1],cnt[2],cnt[3]);
 printf("TOTAL %lld nodes, 0 unresolved boxes\n",total);
}
