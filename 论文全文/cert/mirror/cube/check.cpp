// g++ -O3 -std=c++17 check.cpp -o /tmp/s60c && /tmp/s60c
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
using namespace std;
using ll=int64_t; using Z=__int128;
constexpr int bits=40;
constexpr ll U0=ll(1)<<bits;
constexpr ll LIMIT=ll(1)<<60;
inline ll safe(Z x){if(x>LIMIT||x< -LIMIT) abort();return (ll)x;}
inline ll floor2(Z x,int k=bits){return safe(x>=0? x>>k : - ((-x+((Z(1)<<k)-1))>>k));}
inline ll ceil2(Z x,int k=bits){return -floor2(-x,k);}
inline ll isq(ll x){
  if(x<=0)return 0;
  Z t=Z(x)*U0;
  ll w=ll(sqrt((long double)t));
  while(Z(w)*w>t)--w;
  while(Z(w+1)*(w+1)<=t)++w;
  return w;
}
struct I{
 ll l,h;
 I(int x=0):l(safe(Z(x)*U0)),h(l){}
 I(ll a,ll b):l(a),h(b){if(a>b||b>LIMIT||a< -LIMIT)abort();}
};
inline I operator+(I x,I y){return I(x.l+y.l,x.h+y.h);}
inline I operator-(I x){return I(-x.h,-x.l);}
inline I operator-(I x,I y){return x+(-y);}
inline I operator*(I x,I y){
 Z u=Z(x.l)*y.l,v=Z(x.l)*y.h,w=Z(x.h)*y.l,s=Z(x.h)*y.h;
 return I(floor2(min(min(u,v),min(w,s))),ceil2(max(max(u,v),max(w,s))));
}
inline I operator/(I x,I y){
 if(y.l<=0)abort();
 Z d=Z(U0)*U0;
 return x*I(safe(d/y.h),safe((d+y.l-1)/y.l));
}
inline I sq(I x){
 Z a=Z(x.l)*x.l,b=Z(x.h)*x.h;
 return I(x.l<=0&&x.h>=0?0:floor2(min(a,b)),ceil2(max(a,b)));
}
inline I rot(I x){if(x.h<0)abort();return I(isq(x.l),isq(x.h)+1);}
inline I cs(I x){return rot(1-sq(x));}
inline I mag(I x){ll b=max(-x.l,x.h);return I(b,b);}
inline I sym(I x){ll b=mag(x).h;return I(-b,b);}
inline I lo(I x){return I(x.l,x.l);}
inline I hi(I x){return I(x.h,x.h);}
inline I mid(I x){ll b=(x.l+x.h)/2;return I(b,b);}
inline I rel(I x){return I(0,x.h);}
inline I c(int a){return I(a)/1000;}
inline I c(int a,int b){return I(c(a).l,c(b).h);}
inline I both(I x,I y){return I(max(x.l,y.l),min(x.h,y.h));}
inline bool dis(I x,I y){return max(x.l,y.l)>min(x.h,y.h);}
ostream& operator<<(ostream&o,I v){return o<<"["<<double(v.l)/U0<<","<<double(v.h)/U0<<"]";}

using V=array<I,3>; using A6=array<I,6>; using Box=array<I,4>;
A6 outer_product(V v){return {sq(v[0]),sq(v[1]),sq(v[2]),v[0]*v[1],v[0]*v[2],v[1]*v[2]};}
bool pos(A6 M){
 ll z=0; for(auto x:M)z=max(z,mag(x).h);
 if(z>U0){
   int k=0;while((Z(U0)<<k)<z)++k;
   for(auto& x:M)x=I(floor2(x.l,k),ceil2(x.h,k));
 }
 Z a=M[0].l,b=M[1].l,c=M[2].l;
 if(min({a,b,c})<=0)return false;
 for(Z w:{M[3].l,M[3].h}){
   Z h=a*b-w*w;if(h<=0)return false;
   for(Z f:{M[4].l,M[4].h}) for(Z g:{M[5].l,M[5].h})
    if(h*c+2*w*f*g<=a*g*g+b*f*f)return false;
 }
 return true;
}
int check(I a,I b,I u,I v,I H,I ax,I ay,I az,I ad,I aw,int deg,bool hp,bool tiny=false,I d2=0){
 I A=cs(a),B=cs(b),U=cs(u),Vv=cs(v);
 I sx=sym(ax),sy=sym(ay),sz=sym(az),sd=sym(ad),sw=sym(aw),st=sym(ad+aw);
 I cx=cs(sx),cy=cs(sy),cz=cs(sz),cd=cs(sd),cw=cs(sw),ct=cs(st);
 I p=u*cx,q=v*cy,r=b*cz;
 A6 P{},N{},B0{}; // matrix entries in variables X,W,D
 auto lin=[&](I lp,I ln,I lb,int m){return lp*P[m]+ln*N[m]+lb*B0[m];};
 if(tiny){
   I k=(q+r-p)/r,l=(q+r)/r;
   I m1=p*(1-p/(q+r)),m2=q*r/(q+r),m=m2+c(150);
   I hx=2*m*k/r-2*p/(q+r), hd=-m*l/r,hk=m/sq(r)+I(1)/(q+r);
   if((c(500)+H*hk).l<=0)return 0;
   I phi=hi((sq(hx)+sq(hd))/(4*(c(500)+H*hk)));
   I hp=rel(hi(mag(H)))*phi,db=c(10);
   P={m1-m*sq(k)+c(35)+hp,c(35),c(230)+hp,I(0),m*k*l/2,I(0)};
   N={c(35)+hp,-c(115),c(230)+hp,I(0),I(0),-m*l/2};
   for(int j=0;j<3;j++){N[j]=N[j]+db*cz;B0[j]=-db;}
   I i=1-2*sq(u),j=1-2*sq(v),ca=1-2*sq(sx),cb=1-2*sq(sy),cc=1-2*sq(sz);
   I G=hi(2*(sq(a)+sq(b)*cc-i*ca-j*cb));
   I Y=lo(j*sq(cy)),Z0=lo(-sq(r));
   A6 M={i*sq(cx)+Y+Z0,Z0,Y+Z0,-Z0,-Y-Z0,Z0};
   for(int t=0;t<6;t++)M[t]=M[t]+lin(u*ca/cx,v*cb/cy,b*sq(cz),t);
   auto norm=[](A6 P){
     return hi(I(0,max({(mag(P[0])+mag(P[4])).h,(mag(P[1])+mag(P[5])).h,
                          (mag(P[2])+mag(P[4])+mag(P[5])).h})));
   };
   I err=2*mag(i)+3*mag(j)+4*sq(b)+3*((4*u+a/cx)*norm(P)+(4*v+a/cy)*norm(N)+(2*b+a)*db);
   I coef=c(501),gm=coef*d2,Gmin=2*(c(600)-5*sq(coef)*hi(d2))/(sq(coef)*hi(d2));
   for(int t=0;t<3;t++)M[t]=M[t]-sq(err)*sq(gm)/Gmin-3*db*b;
   I h=i*sq(cx)+j*sq(cy)-r*(p-q);
   if(h.l<=0||G.l<=0)return 1;
   V X={-r/h,-I(1)/h,(j*sq(cy)+r*q)/h};
   V W={k*X[0]+I(1)/r,k*X[1],k*X[2]-l};
   V D={I(0),I(0),I(1)};
   auto cross=[](V x,V y)->A6{
     return {2*x[0]*y[0],2*x[1]*y[1],2*x[2]*y[2],
     x[0]*y[1]+x[1]*y[0],x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1]};
   };
   array<A6,6> T={outer_product(X),outer_product(W),outer_product(D),cross(X,W),cross(X,D),cross(W,D)};
   A6 F{};
   for(int n=0;n<6;n++){
      if(n<2)F[n]=I(1)/G;
      for(int j=0;j<6;j++)F[n]=F[n]+M[j]*T[j][n];
   }
   if(!pos(F))return 1;
 }else{
 if((q-p).l<=0||(r+H).l<=0)return 0;
 I ee=c(650),eta=c(365),db=c(30),base=c(3450);
 I px,pd,nx,nd,bx=hp? I(0):db;
 if(hp){
   I am=hi(p*q/(q-p))+c(70);
   px=0;nx=0;pd=am+base;nd=base;
 }else{
   I z=q-p,w=r+H,cross=q+z*q/w;
   I kx=hi(z+sq(z)/w+ee*cross)+c(40);
   I kd=hi(q+sq(q)/w+cross/ee)+c(40);
   px=-(1-eta)*kx;nx=eta*kx+c(5);pd=c(680);nd=kd+pd;
 }
 I i=1-2*sq(u),j=1-2*sq(v),ca=1-2*sq(sx),cb=1-2*sq(sy),cc=1-2*sq(sz);
 I G=2*(sq(a)+sq(b)*cc-i*ca-j*cb);
 I Bf=2*(sq(u)+sq(v)-sq(a)-sq(b)+i*sq(sx)+j*sq(sy)-sq(b)*sq(sz));
 I J=-i*cx*sx-j*cy*sy+sq(b)*cz*sz;
 I L=G*u*ca/cx+2*J*(4*u-a/cx)*sx;
 I M=G*v*cb/cy+2*J*(4*v+a/cy)*sy;
 I T=G*b*sq(cz)-Bf*b+2*J*(2*b*cz+a)*sz;
 auto diag=[&](I P,I N,I db){return L*P+M*N-db*T+2*H*(P-N+db*cz);};
 I X=G*i*sq(cx)-2*H*p+diag(px,nx,bx);
 I Y=G*j*sq(cy)+2*H*q,Z0=-G*sq(r)+2*H*r;
 I D=lo(diag(pd,nd,db));
 V K={p,-q,-r},JM={-i*(sq(cx)+ca)/2,-j*(sq(cy)+cb)/2,sq(b)*(sq(cz)+cc)/2};
 V JD={i*sq(sx),j*sq(sy),-sq(b)*sq(sz)},S1,S2;
 for(int m=0;m<3;m++){S1[m]=mid(K[m]);S2[m]=mid(JM[m]);}
 A6 Q=outer_product(S1),R=outer_product(S2),base1={X+D,Y+D,Z0,-D,I(0),I(0)};
 bool done=false;
 for(I part:{c(45),c(90),c(165),c(250)}){
  A6 F;
  for(int m=0;m<6;m++)F[m]=2*(Q[m]+R[m])*(1-part)+base1[m];
  for(int m=0;m<3;m++)F[m]=F[m]-6*(1-part)/part*(sq(K[m]-S1[m])+sq(JM[m]-S2[m]))-3*sq(JD[m])/2;
  if(pos(F)){done=true;break;}
 }
 if(!done)return 1;
 P={px,I(0),pd,I(0),I(0),I(0)};
 N={nx,I(0),nd,I(0),I(0),I(0)};
 B0={-bx,I(0),-db,I(0),I(0),I(0)};
 }
 A6 p0={u*a,-v*a,-u*b,v*b,U*Vv-u*v,-U*Vv-u*v};
 A6 r0={U*a,Vv*a,U*b,Vv*b,u*Vv+v*U,v*U-u*Vv};
 A6 c0={cx,cy,ct,cw,cd,cd},s0={sx,sy,st,sw,sd,sd};
 if(p0[4].l<0)return 0;
 array<I,11> t{},S{};
 A6 w2,Ln,C,Jn;
 for(int m=0;m<6;m++){t[m]=1+p0[m]*c0[m];w2[m]=sq(r0[m]*s0[m]);}
 t[6]=1-a*b*cz+A*B;t[7]=1-a*b*cz-A*B;
 t[8]=2*sq(u);t[9]=2*sq(v);t[10]=2*sq(b);
 for(auto& f:t)f=I(max(f.l,ll(0)),f.h);
 I u1=u*Vv/U,v1=v*U/Vv;
 A6 J4coef{};
 for(int m=0;m<6;m++)J4coef[m]=lin((v+u1)/cx,(u+v1)/cy,I(0),m);
 I d4=J4coef[2];
 if(d4.l<0)return 0;
 auto run=[&](I h,I ll2,I ll3,bool tail,I rat){
   h=h+b*sz*(S[6]+S[7]);
   I DP=(2*u*S[8]+2*a*Jn[0]-2*b*Jn[2]+(-v+u1)*Jn[5]+h*sx)/cx;
   I DN=(2*v*S[9]-2*a*Jn[1]+2*b*Jn[3]+(-u+v1)*Jn[5]-h*sy)/cy;
   I DB=2*b*(S[10]+ll2+ll3)+2*v*Jn[3]-2*u*Jn[2]-a*cz*(S[6]+S[7])-b*(A/B)*(S[6]-S[7])-h*sz;
   I E=C[4]*cx*cy-d4*Jn[4];
   if(!tail){
     I bound=((sq(r0[4])*cd*rat-p0[4])*cx*cy-d4*cd)*S[4];
     E=I(max(E.l,bound.l),E.h);
   }
   I Y=lo(2*C[1]*cy),Z1=tail&&!tiny? I(0):lo(a*b*cz*(S[6]+S[7])),T=lo(2*C[2]*cx*cz);
   A6 F={2*C[0]*cx+Y+Z1,2*C[3]*cy*cz+Z1+T,C[5]*cx*cy+E+Y+Z1+T,-Z1,-Y-Z1,Z1+T};
   for(int t=0;t<6;t++){
     F[t]=F[t]+lin(DP,DN,DB,t);
     if(t!=2)F[t]=F[t]-J4coef[t]*Jn[4];
   }
   if(tail&&!tiny)return min({F[0].l,F[1].l,F[2].l})>=0
       && max({mag(F[3]).h,mag(F[4]).h,mag(F[5]).h})==0;
   return pos(F);
 };
 // finite levels: scaled by 1.4^{-n}
 I g=c(1400);
 S.fill(1);Ln.fill(0);
 for(int n=1;n<deg;n++){
  for(int m=0;m<6;m++){
   I tmp=(S[m]+Ln[m]*t[m])/g;
   S[m]=(S[m]*t[m]+w2[m]*Ln[m])/g;Ln[m]=tmp;
  }
  for(int m=6;m<11;m++)S[m]=S[m]*t[m]/g;
  if(n==1)continue;
  I ratio;
  for(int m=0;m<6;m++){
   C[m]=sq(r0[m])*c0[m]*Ln[m]-p0[m]*S[m];
   if(m==0||m==3||m==4){
     ratio=I(n)/(t[m]+(n-1)*mag(s0[m]*r0[m]));
     I bound=(sq(r0[m])*c0[m]*ratio-p0[m])*S[m];
     C[m]=I(max(C[m].l,bound.l),C[m].h);
   }
   Jn[m]=S[m]*c0[m]-p0[m]*sq(s0[m])*Ln[m];
  }
  I h=2*(C[0]*sx+C[1]*sy)/a;
  if(!run(h,sq(st)*Ln[2],sq(sw)*Ln[3],false,ratio))return n;
 }
 for(int e:{0,3,4,6}){
  S.fill(0);C.fill(0);Jn.fill(0);S[e]=1;
  I h=0,ll2=0,ll3=0;
  if(e<6){
   I ri=r0[e],pi=p0[e],si=s0[e],ci=c0[e];
   I ratio=I(deg)/(t[e]+(deg-1)*mag(si*ri));
   C[e]=lo(sq(ri)*ci*ratio-pi);
   Jn[e]=ci-pi*rel(mag(si)/ri);
   if(e==0)h=2*sym(ri*ci+mag(pi*si))/a;
   if(e==3)ll3=rel(mag(si)/ri);
  }
  if(e==0){
   for(int j:{1,2,5,7,8,9,10}){
    if(!tiny&&j==9)continue;
    I ratio=hi(t[j]+(j<6?mag(r0[j]*s0[j]):I(0)))/lo(t[0]);
    if((ratio*deg).h>=(deg-1)*U0)return 100+j;
    I y=1;
    for(int z=1;z<deg;z++)y=y*ratio;
    S[j]=rel(y*ratio);
    if(j<6){
      I L=rel(y*deg/lo(t[0]));
      if(p0[j].h>0)return 110+j;
      Jn[j]=c0[j]*S[j]-p0[j]*sq(s0[j])*L;
      if(j==1)h=h+2*(sq(r0[j])*c0[j]*L-p0[j]*S[j])*sy/a;
      if(j==2)ll2=sq(st)*L;
    }
   }
  }
  if(!run(h,ll2,ll3,true,I(0)))return 140+e;
 }
 return -1;
}

int eval(Box P,bool outer){
 auto [a,b,u,v]=P;
 I x,y,z,d,w,hlim,H;
 if(outer){
  for(I t:{a-v,b-u})if(dis(t,c(-35,35)))return -2;
  if(dis(a-v+u-b,c(-45,45)))return -2;
  for(I t:{sq(a)+sq(b),sq(u)+sq(v)})if(dis(t,c(700,790)))return -2;
  x=c(35);y=c(55);z=c(130);d=c(25);w=c(110);
  H=both(a-v+u-b,c(-45,45));
 }else{
  I r=a,d0=b,du=u,dv=v,rr=sq(r);
  I m=rot(I(1)/3+rr*(d0-c(500))/2);
  a=m+r/2;b=m-r/2;u=b+du*rr;v=a+dv*rr;
  I d1=d0+du*(u+b)+dv*(v+a);
  if(dis(d1,c(250,750)))return -2;
  x=d=c(200)*rr;y=c(250)*rr;z=w=c(440)*rr;
  hlim=y;
  H=(du-dv)*rr;
 }
 H=H-u*rel(1-cs(x))+v*rel(1-cs(y))+b*rel(1-cs(z));
 if(!outer){
   if(dis(H,sym(hlim)))return -2;
   H=both(H,sym(hlim));
 }
 for(bool hp:{true,false}){
   if(hp? H.h<=0:H.l>0)continue;
   I H0=hp?I(max(ll(0),H.l),H.h):I(H.l,min(ll(0),H.h));
   int t=check(a,b,u,v,H0,x,y,z,d,w,50,hp,0);
   if(t>=0)return t+(hp?200:0);
 }
 return -1;
}
int passed=0,rejected=0,total=0;
bool divide(Box P,bool outer,int depth=0){
 ++total;
 int t=eval(P,outer);
 if(t<0){
  if(t==-2)++rejected;else ++passed;
  return true;
 }
 if(depth>=22){
   cerr<<"failed "<<t<<" after "<<total<<" nodes ";
   for(auto e:P)cerr<<e<<" ";
   cerr<<endl;return false;
 }
 int k=0;double mx=0,r=double(P[0].h)/U0;
 for(int j=0;j<4;j++){
  double l=P[j].h-P[j].l;
  if(!outer&&j)l*=r*r*(j==1?.85:1);
  if(l>mx){mx=l;k=j;}
 }
 ll cut=(P[k].l+P[k].h)/2;
 Box A=P,B=P;A[k].h=cut;B[k].l=cut;
 return divide(A,outer,depth+1)&&divide(B,outer,depth+1);
}
int main(){
 bool all=true;
 for(int l=0;l<100;l+=5){
   I dist=c(l,l+5),rr=sq(dist),d0=c(-900,900),delta=c(500)*rr;
   I z=rot(I(1)/3+rr*(d0-c(500))/2);
   I a=z+dist/2,b=z-dist/2;
   int t=check(a,b,b+sym(delta),a+sym(delta),sym(delta),delta,delta,delta,2*delta,2*delta,50,false,true,rr);
   if(t>=0){cerr<<"small "<<l<<" error "<<t<<endl;all=false;}
 }
 cout<<"small blocks=20 passed="<<all<<endl;
 for(int out=0;out<=1;out++){
 for(int a=out?746:100;a<(out?817:400);a+=(out?12:25)){
    Box P=out?Box{c(a,min(817,a+12)),c(312,425),c(312,425),c(746,817)}:Box{c(a,a+25),c(250,750),c(-200,200),c(-200,200)};
    passed=rejected=total=0;
    if(!divide(P,out))all=false;
    cout<<a<<" nodes="<<total<<" pass="<<passed<<" excluded="<<rejected<<endl;
 }
 }
 return !all;
}
