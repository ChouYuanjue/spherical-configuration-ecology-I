// Seven points. Global comparison on the entire angular domain.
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

I mid(R x){return (x.l+x.h)/2;}
I norm1(R x){return max(-x.l,x.h);}
R ab(R x){return R(norm1(x));}
R pp(R x){return R(max(0LL,x.l),max(0LL,x.h));}
R root(R x){
 auto f=[](I v){assert(v>=0);W y=W(v)*S;I j=(I)sqrt((long double)y);
     assert(j>=0&&j<8*S);while(W(j)*j>y)--j;while(W(j+1)*(j+1)<=y)++j;
     assert(W(j)*j<=y&&W(j+1)*(j+1)>y);return j;};
 return {f(x.l),f(x.h)+1};
}
R co(R a){
 I l=max({0LL,a.l,-a.h}),h=norm1(a);
 assert(h<=2*S);
 if(h<=S)return cosine({l,h});
 if(l>=S)return cosine({2*S-h,2*S-l});
 return R(-S,cp(min(l,2*S-h)).h);
}
R si(R a){return co(R(S/2)-a);}
using Box=array<R,6>;
constexpr int wt[]={2,2,2,1,1,1,2,2,2,2,2,2};
constexpr int leftIndex[]={0,0,1},rightIndex[]={1,2,2};
constexpr int phi[]={3,3,4},psi[]={4,5,5};
R refer[12];
const R mult=rat(1000000,1270702);
constexpr int N=140;
R tot[N+1];R cap=rat(104,100);
void prepare(){
 init();
 R a=divi(R(S)+root(rat(14)),6),b=divi(times(a,2)-R(S),4);
 R r=root(R(S)-square(a)),v=root(R(S)-square(b)-rat(7,12));
 R f[]={-a,b,b,times(square(a),2)-R(S),R(S)-times(square(v),2),R(S)-times(square(v),2),
    -a*b+r*v,-a*b+r*v,rat(-1,6),-a*b-r*v,-a*b-r*v,times(square(b),2)-R(S)};
 for(int i=0;i<12;i++){refer[i]=R(f[i].h);assert(refer[i].h<=rat(270702,1000000).l);}

  for(int n=3;n<=N;n++) {
    for(int i=0;i<12;i++)tot[n]=tot[n]+times(power((R(S)+refer[i])*mult,n),wt[i]);
  }
}
struct Line{R val,dt[6],err;};
long long nrows=0;long long cnt[30]={},nodes=0; int depthMax=0,powMax=0;
int test(Box p){
 auto [a,b,c,h,x,y]=p;
 if((x+h).l>S||h.l>y.h)return 1;
 R l[3]={-co(h),co(x),co(y)},s[3]={si(h),si(x),-si(y)};
 R u[3],v[3],t[12],z[3];
 for(int i=0;i<3;i++){
   u[i]=co(p[i]);v[i]=si(p[i]);t[i]=l[i]*u[i];z[i]=s[i]*u[i];t[i+3]=co(times(p[i],2));
 }
 R g[3]={x+h,y-h,x+y-R(S)},cg[3],sg[3];
 for(int j=0;j<3;j++){
   int i=leftIndex[j],k=rightIndex[j];cg[j]=-co(g[j]);sg[j]=si(g[j]);
   R H=cg[j]*u[i]*u[k],V=v[i]*v[k];
   t[6+j]=H+V;t[9+j]=H-V;
 }
 I side=-S;
 for(int i=0;i<12;i++){
   t[i]=R(max(-S,t[i].l),min(S,t[i].h));
   if(i!=3)side=max(side,t[i].h);
 }
 R A=-t[0],B=divi(t[1]+t[2],2),M0=divi(z[1]-z[2],2),H=z[0],K=-divi(z[1]+z[2],2),D=divi(t[1]-t[2],2);
 auto inside=[&](int a0,int b0,int b1,int m0,int m1,int h0,int dk){
   return A.l*1000>=a0*S&&B.l*1000>=b0*S&&B.h*1000<=b1*S&&M0.l*1000>=m0*S&&M0.h*1000<=m1*S
       &&H.h*1000<=h0*S&&norm1(D)*1000<=dk*S&&norm1(K)*1000<=dk*S;
 };
 bool small=inside(620,0,301,550,1000,260,200);
 if(max(t[3].h,side)*1000<=300*S&&small)return 3;
 if(t[3].h*1000<=520*S&&side*1000<=420*S&&A.h*1000<=870*S&&inside(700,70,280,620,800,160,120))return 4;
 if(t[0].h<=t[2].l&&t[1].h<=t[2].l&&(H-times(K,2)).h<0)return 5;
 if(t[1].l>t[2].h&&K.h<0)return 5;
 if(A.l>0&&D.l>0&&H.l>2*K.h&&(M0*D-K*(A+B)).l>0&&t[0].h<=t[2].l)return 5;
 if((H*B-A*K).l>0&&(A*M0+H*D).l>0&&t[6].l>t[7].h&&t[9].l>t[10].h)return 5;
 Line ed[12]={};
 R rad[6],C[3],Z[3],center[6];
 for(int i=0;i<6;i++){center[i]=R(mid(p[i]));rad[i]=PI*ab(p[i]-center[i]);}
 for(int i=0;i<3;i++){
   C[i]=co(center[i]);Z[i]=si(center[i]);
   int j=3+i;R X=co(center[j]),Y=si(center[j]);int sg=i==0?-1:1;
   ed[i].val=times(C[i]*X,sg);ed[i].dt[i]=times(Z[i]*X,-sg);ed[i].dt[j]=times(C[i]*Y,-sg);
   ed[i].err=divi(pp(t[i])*(square(rad[i])+square(rad[j])),2)+v[i]*ab(s[i])*rad[i]*rad[j];
   ed[j].val=square(C[i])-square(Z[i]);ed[j].dt[i]=times(C[i]*Z[i],-4);ed[j].err=times(pp(t[j])*square(rad[i]),2);
 }
 for(int j=0;j<3;j++){
   int i=leftIndex[j],k=rightIndex[j],f=phi[j],r=psi[j];
   R theta=times(center[f],j==1?-1:1)+center[r]-R(j==2?S:0);
   R X=-co(theta),Y=si(theta),d=rad[f]+rad[r];
   for(int h=0;h<2;h++){
     int n=6+j+3*h,sign=h?-1:1;auto &o=ed[n];
     o.val=C[i]*C[k]*X+times(Z[i]*Z[k],sign);
     o.dt[i]=-Z[i]*C[k]*X+times(C[i]*Z[k],sign);
     o.dt[k]=-Z[k]*C[i]*X+times(C[k]*Z[i],sign);
     o.dt[r]=Y*C[i]*C[k];o.dt[f]=times(o.dt[r],j==1?-1:1);
     o.err=divi(pp(t[n])*(square(rad[i])+square(rad[k]))+pp(cg[j])*u[i]*u[k]*square(d),2)
       +ab(v[i]*v[k]*cg[j]+times(u[i]*u[k],sign))*rad[i]*rad[k]
       +ab(sg[j])*(v[i]*u[k]*rad[i]+v[k]*u[i]*rad[k])*d;
   }
 }
 // Centered lower bound for a linear combination of the twelve inner products.
 auto line=[&](R *f,R constant){
   R G[6],sum=constant,nat=constant;
   for(int i=0;i<12;i++)if(f[i].h){
      assert(f[i].l>=0);
      sum=sum+f[i]*(ed[i].val-R(ed[i].err.h));
      nat=nat+f[i]*R(t[i].l);
      for(int j=0;j<6;j++)if(ed[i].dt[j].l||ed[i].dt[j].h)G[j]=G[j]+f[i]*ed[i].dt[j];
   }
   for(int j=0;j<6;j++)sum=sum-ab(G[j])*rad[j];
   return max(sum.l,nat.l);
 };


 // A common lower bound for sum_i wt_i*z_i^j is intercept+j*slope
 // for every j >= n.  Only the two endpoints need to be checked.
 R zn[12],cn[12];
 for(int i=0;i<12;i++){
   zn[i]=R((pp(R(S+mid(ed[i].val)))*mult).l);
   cn[i]=square(zn[i]);
 }
 for(int n=3;n<=N;n++){
   R f[12],constant,intercept;
   for(int i=0;i<12;i++){
     if(n==12&&zn[i].l>cap.l){zn[i]=R(cap.l);cn[i]=power(zn[i],11);}
     // At the start of this iteration cn encloses zn^(n-1).
     f[i]=times(cn[i]*mult,wt[i]);
     constant=constant+f[i]-times(cn[i],wt[i]);
     R next=cn[i]*zn[i];
     intercept=intercept+times(cn[i]-times(next-cn[i],n-1),wt[i]);
     cn[i]=next;
   }
   nrows++;R slope(line(f,constant));
   if((times(slope,n)+intercept).l<=tot[n].h)return -1;
   if(slope.l>=0){powMax=max(powMax,n);return 8;}
   int last=n==3?3:min(n<12?11:N,n+n/2);
   while(last>n&&(times(slope,last)+intercept).l<=tot[last].h)last--;
   if(last>n){
     for(int i=0;i<12;i++)cn[i]=cn[i]*power(zn[i],last-n);
     n=last;
   }
 }
 return -2;
}
bool visit(Box p,int depth){
 nodes++;depthMax=max(depthMax,depth);
 int k=test(p);if(k>0){cnt[k]++;return true;}
 cnt[10-k]++;
 if(depth>100||nodes>8000000){
   cout<<"OPEN "<<nodes<<" d="<<depth<<" reason "<<k<<endl;
   for(auto r:p)cout<<setprecision(12)<<mid(r)*1./S<<" ";
   cout<<endl;return false;
 }
 int j=-1;I len=-1;
 for(int i=0;i<6;i++){
   I d=(p[i].h-p[i].l)*(i<3?8:5);if(d>len){len=d;j=i;}
 }
 R z=p[j];I half=mid(z);assert(z.l<half&&half<z.h);
 p[j].l=half;if(!visit(p,depth+1))return false;
 p[j]=R(z.l,half);return visit(p,depth+1);
}
int main(){
 prepare();
 bool ok=visit({R(0,S/2),R(0,S/2),R(0,S/2),R(0,S),R(0,S),R(0,S)},0);
 if(!ok)return 1;
 cout<<"PASS nodes "<<nodes<<" depth "<<depthMax<<" largest final start "<<powMax<<" rows "<<nrows<<endl;
 I total=0;for(int j=1;j<=8;j++){total+=cnt[j];cout<<j<<" "<<cnt[j]<<endl;}
 assert(nodes==2*total-1);
}
