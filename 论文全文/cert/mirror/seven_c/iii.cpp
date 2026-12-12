// Seven-point mirror, cases III and IV. Dyadic interval arithmetic.
#include<bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error enable assertions
#endif
using I=long long;
const I S=1LL<<26;
I dn(I x,I y){assert(y>0);return x>=0?x/y:-((-x+y-1)/y);}
I up(I x,I y){return -dn(-x,y);}
struct R{I l,h;R(int x=0):l(x*S),h(x*S){} R(I a,I b):l(a),h(b){assert(a<=b);}};
R operator+(R a,R b){return R(a.l+b.l,a.h+b.h);}
R operator-(R a){return R(-a.h,-a.l);}
R operator-(R a,R b){return a+(-b);}
R operator*(R a,R b){
 I p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;
 return R(dn(min({p,q,r,s}),S),up(max({p,q,r,s}),S));}
R operator*(int k,R a){return R(min(k*a.l,k*a.h),max(k*a.l,k*a.h));}
R rat(I a,I b=1000){return R(dn(a*S,b),up(a*S,b));}
R operator/(R a,int k){return R(dn(a.l,k),up(a.h,k));}
R inv(R a){assert(a.l>0);return R(dn(S*S,a.h),up(S*S,a.l));}
R sq(R a){auto x=max({0LL,a.l,-a.h}),y=max(-a.l,a.h);return R(dn(x*x,S),up(y*y,S));}
R pos(R a){return R(max(0LL,a.l),max(0LL,a.h));}
R root(R a){I l=sqrt(a.l*S),h=sqrt(a.h*S)+1;assert(l*l<=a.l*S&&h*h>=a.h*S);return R(l,h);}
R ab(R a){return R(max({0LL,a.l,-a.h}),max(-a.l,a.h));}
R clip(R a,R b){return R(max(a.l,b.l),min(a.h,b.h));}
using Box=array<R,6>;

R operator/(R a,R b){return a*inv(b);}
struct Pair {
 R t,c,i,j,Tp,Tm,dp,dm;
 void init(R H){Tp=t+H*c;Tm=t-H*c;dp=H*i+j;dm=H*i-j;}
 // mode=+1 evaluates (t-x)_+, mode=-1 evaluates (x-t)_+.
 // same is the branch sign if x is one of our two entries, zero otherwise.
 I cert(R x,R H,int mode,int same)const{
    R y=mode*(t-x),q=mode*c;
    if(same==1)return (2*pos(-q)*dm).l;
    if(same==-1)return (2*pos(q)*dp).l;
    R full=2*(i*y+j*q),lo=y-H*ab(q),hi=y+H*ab(q);
    if(lo.l>=0)return full.l;
    if(hi.h<=0)return 0;
    I active=LLONG_MAX;
    if(q.h>=0)active=min(active,(2*pos(q)*dp).l);
    if(q.l<=0)active=min(active,(2*pos(-q)*dm).l);

    return min({0LL,max(full.l,active+(2*i*pos(lo)).l),active});
 }

};
bool small_case;
int Q0;
int trial(Box z,bool iv,bool stage,int dir){
 // Stage zero: H=|k|, f=-d, s=h.  Stage one: normalized H,f,s.
 auto [a,b,m,H,f,s]=z;
 R q=rat(Q0),zmin=(1-q)/2,rmin=small_case?zmin:rat(240),Rmax=rat(small_case?817:843),L,K,d,h,k;
 if(!stage){ h=s; k=iv?-H:H;d=-f; if(!iv&&(h-2*k).h<0)return 1; }
 else{
    L=iv?s:s*(1-f);K=iv?R(-1):(1-s)*(1-f);
    h=L*H;k=K*H;d=-f*H;
 }
 R X=b+d,Y=b-d;
 if(Y.l>q.h ||(X+a).h<0||(m+ab(k)).l>Rmax.h)return 1;
 R rs=1-sq(a)-sq(h),us=1-sq(X)-sq(m-k),vs=1-sq(Y)-sq(m+k);
 if(!small_case&&(h.l>rat(260).h||ab(k).l>rat(200).h||ab(d).l>rat(200).h))return 1;
 if(rs.h<rmin.l || min(us.h,vs.h)<zmin.l)return 1;
 rs=clip(rs,{rmin.l,S});us=clip(us,{zmin.l,S});vs=clip(vs,{zmin.l,S});
 R r=root(rs),u=root(us),v=root(vs),V=u*v,ell=(u+v)/2;
 R Z=sq(b)-sq(d)-sq(m)+sq(k)+V;
 if(Z.l>q.h||(-a*X+h*(m-k)+r*u).l>q.h||(-a*Y-h*(m+k)+r*v).l>q.h)return 1;
 if(!stage){
    if(a.l<S/2||m.l<S/2||b.l<0||(small_case&&(iv?H:h+k+f).h>S/2))return -1;
    if(((a*m+h*d).l<=0||(r/ell).h>=2*S||(r*m/ell-3*(a+b*r/ell)).h>=0))return -2;
    return 2;
 }
 if(!iv&&(L*b-a*K).l>=0)return 1;
 if(!iv&&(1-2*a+4*b).l>=0&&(2*a*sq(m)+b-q).l>=0&&(a*m+h*d-h/4).l>0)return 1;
 R W=1-2*rs,D=Z-2*V;
 // Hold a,b,d fixed.  dm/dt = -M H/m.
 R iiiM[]={R(1)/2,K/2-L/4,R(0),R(1),K/2};
 R ivM[]={R(3),R(1),R(2),R(0),R(4),R(5),R(1)/2,R(2),R(3),R(1),R(0)};
 R M=iv?ivM[dir]:iiiM[dir];
 R eta=iv?(dir>=7?R(-1):R(0)):R(1),xi=iv?R(-1):R(1)/2;
 R C=2*(m*K+b*f),J=2*(m*xi-M*H*k/m);
 R JH=m*eta-h*M*H/m,delta=C/(2*ell);
 R U=dir==1&&!iv?-L/2:2*(M-K*xi);
 R ell1=(U*ell-J*delta)/(2*V),d1=(J*ell-U*sq(H)*delta)/(2*V);
 R V1=(U*(sq(ell)+sq(H)*sq(delta))-J*C)/V;
 R t=-a*b-h*k,c=m*L+a*f,i=-K*eta-L*xi;
 R m1=r*ell1-L*eta*ell/r;
 R m2=r*d1-L*eta*sq(H)*delta/r;
 Pair P{t+r*ell,c+r*delta,i+m1,JH+m2};
 Pair N{t-r*ell,c-r*delta,i-m1,JH-m2};
 Pair Y0{1-us-vs,2*C,-2*U,2*J};
 if(iv){
   if(P.c.l>0)return 1;
   P.c=pos(-P.c);P.j=-P.j; Y0.c=-Y0.c;Y0.j=-Y0.j;
 }
 P.init(H);N.init(H);Y0.init(H);
 if(P.Tp.l>q.h||Y0.Tp.l>q.h)return 1;
 R F=2*(2*sq(h)+4*(sq(m)+sq(k)))+1+2*sq(a)+4*(sq(b)+sq(d))-7;
 R B=4*(a*L+2*b*K+2*m*f)*(a*eta+2*b*xi+2*d*M*H/m)+2*(L*eta-U)*F;
 R W1=4*L*eta,Z1=2*(M+K*xi)+V1,D1=2*(M+K*xi)-V1;
 R B0=4*(iv?L+2:pos(L-2*K))*(eta-2*xi),B1=B;
 if((B1+B0).l<=0)return -3;
 Pair pairs[3]={P,N,Y0};
 int coeff[3]={2,2,1};
 R terms[3]={W,Z,D},speeds[3]={W1,2*Z1,2*D1};
 for(int g=0;g<9;g++){
    int id=g/2;
    R x=g>=6?terms[g-6]:(g%2?pairs[id].Tm:pairs[id].Tp);
    // Two representations of the same piecewise linear function.
    I primary=0,dual=(B1-x*B0).l;
    for(int l=0;l<3;l++){
       if(l+6!=g){primary+=(speeds[l]*pos(terms[l]-x)).l;dual+=(speeds[l]*pos(x-terms[l])).l;}
       primary+=coeff[l]*pairs[l].cert(x,H,1,l==id?((g%2)?-1:1):0);
       dual+=coeff[l]*pairs[l].cert(x,H,-1,l==id?((g%2)?-1:1):0);
    }
    if(primary<0&&dual<0)return -10-g;
 }
 return 2;
}
int check(Box z,bool iv,bool stage){
 int k=trial(z,iv,stage,0);
 if(!stage||k>=0)return k;
 for(int i=1;i<(iv?11:5);i++){k=trial(z,iv,stage,i);if(k>=0)return k==2?3:k;}
 return k;
}
R rg(int a,int b){return R(rat(a).l,rat(b).h);}
bool run(bool iv,bool stage){
 vector<pair<Box,int>> stack;
 Box init;
 if(small_case&&!stage)init={rg(0,817),rg(-817,Q0),rg(0,817),rg(0,817),rg(0,817),rg(0,817)};
 else if(small_case)init={rg(500,817),rg(0,Q0),rg(500,817),rg(0,500),rg(0,iv?3000:1000),iv?rg(0,2000):R(rat(2,3).l,S)};
 else if(!stage)init={rg(620,872),rg(0,420),rg(550,843),rg(0,200),rg(0,200),rg(0,260)};
 else init={rg(620,872),rg(0,420),rg(550,843),rg(0,iv?200:590),rg(0,iv?3000:1000),iv?rg(0,2000):R(rat(2,3).l,S)};
 stack.push_back({init,0});
 int nodes=0,depth=0,geo=0,pass=0,second=0;
 while(stack.size()){
    auto [z,n]=stack.back();stack.pop_back();
    int k=check(z,iv,stage);nodes++;depth=max(depth,n);
    if(k==1){geo++;continue;}
    if(k>=2){pass++;if(k==3)second++;continue;}
    if(n>111||nodes>5000000){
       cout<<"OPEN "<<(iv?"IV":"III")<<" stage "<<stage<<" reason "<<k<<" depth "<<n<<" nodes "<<nodes<<endl;
       for(auto x:z)cout<<setprecision(11)<<x.l*1./S<<" "<<x.h*1./S<<endl;
       return false;
    }
    int j=0;
    for(int p=1;p<6;p++)if((z[p].h-z[p].l)*(stage&&p>=4?1:5)>(z[j].h-z[j].l)*(stage&&j>=4?1:5))j=p;
    I mid=(z[j].h+z[j].l)/2;assert(mid>z[j].l&&mid<z[j].h);
    auto c=z;c[j].l=z[j].h=mid;stack.push_back({c,n+1});stack.push_back({z,n+1});
 }
 assert(2*(geo+pass)==nodes+1);
 cout<<"PASS "<<(iv?"IV":"III")<<" stage "<<stage<<" nodes "<<nodes<<" depth "<<depth<<" geometry "<<geo<<" verified "<<pass<<" second "<<second<<endl;
 return true;
}
int main(){
 bool ok=true;
 for(bool small_:{true,false}){
    small_case=small_;
    Q0=small_case?320:420;
    cout<<"q="<<Q0<<"/1000 w="<<(small_case?320:520)<<"/1000"<<endl;
    for(bool iv:{false,true})for(bool stage:{false,true})ok=run(iv,stage)&&ok;
 }
 return !ok;
}


