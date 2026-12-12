// Exact integer interval certificate: an eight-point configuration containing
// an antipodal pair has strictly larger shifted moments n>=4 than the
// height-squared 1/3 square antiprism. All comparisons are outward-rounded.
// Build: g++ -O3 -std=c++17 eight_antipodal_all_moments_certificate.cpp -o cert
// Run: ./cert
#include <bits/stdc++.h>
using namespace std; using I=long long; using W=__int128_t;
const I S=1LL<<45; const int M=1<<16; const I STEP=S/M;
I dn(W a,W b){assert(b>0);W q=a>=0?a/b:-((-a+b-1)/b);assert(q>-(W(1)<<63)&&q<(W(1)<<63));return (I)q;} I up(W a,W b){return -dn(-a,b);}
I ml(I a,I b){return dn((W)a*b,S);} I mh(I a,I b){return up((W)a*b,S);}
struct R{I l,h; R(I a=0):l(a),h(a){} R(I a,I b):l(a),h(b){assert(a<=b);}};
R operator+(R a,R b){return {a.l+b.l,a.h+b.h};} R operator-(R a,R b){return {a.l-b.h,a.h-b.l};} R operator-(R a){return {-a.h,-a.l};}
R operator*(R a,R b){W p[]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {dn(*min_element(p,p+4),S),up(*max_element(p,p+4),S)};}
R rat(I a,I b=1){return {dn((W)a*S,b),up((W)a*S,b)};} R times(R a,I k){return k>=0?R(a.l*k,a.h*k):R(a.h*k,a.l*k);} R divi(R a,I k){assert(k>0);return {dn(a.l,k),up(a.h,k)};}
R inv(R a){assert(a.l>0);return {dn((W)S*S,a.h),up((W)S*S,a.l)};} R operator/(R a,R b){return a*inv(b);}
I sl(I a){assert(a>=0);W n=(W)a*S;I x=sqrtl((long double)n);while((W)x*x>n)--x;while((W)(x+1)*(x+1)<=n)++x;return x;}
R root(R a){assert(a.l>=0);I l=sl(a.l),h=sl(a.h);return {l,h+((W)h*h<(W)a.h*S)};}
R square(R a){I mn=max({0LL,a.l,-a.h}),mx=max(abs(a.l),abs(a.h));return {ml(mn,mn),mh(mx,mx)};}
R power(R a,int n){assert(n>=0&&a.l>=0);R r(S);while(n){if(n&1)r=r*a;n>>=1;if(n)a=a*a;}return r;}
R atan_inv(int n){R t=rat(1,n),v(0);for(int j=0;j<32;j++){R q=divi(t,2*j+1);v=j%2?v-q:v+q;t=t*rat(1,n*n);}return v+R(0,up(t.h,65));}
R PI; vector<R> cs(M+1); R cosTaylor(R x){R y=square(x),t(S),v(S);for(int j=1;j<=18;j++){t=divi(t*y,(2*j-1)*(2*j));v=j%2?v-t:v+t;} // 4^38/38! < 2^-45, independently check in README
return {max(-S,v.l-1),min(S,v.h+1)};}
void init(){PI=times(atan_inv(5),16)-times(atan_inv(239),4);assert(PI.l>3*S&&PI.h<4*S);for(int j=0;j<=M;j++)cs[j]=cosTaylor(PI*R(j*STEP));}
R cp(I x){assert(0<=x&&x<=S);int j=x/STEP;I u=x-j*STEP;if(!u)return cs[j];assert(j<M);R a=cs[j],b=cs[j+1];I er=up((W)2*STEP*STEP,S);return {max(-S,dn((W)a.l*(STEP-u)+(W)b.l*u,STEP)-er),min(S,up((W)a.h*(STEP-u)+(W)b.h*u,STEP)+er)};}
R cosine(R x){return {cp(x.h).l,cp(x.l).h};}
R sine(R x){R d=x-rat(1,2);I l=max({0LL,d.l,-d.h}),h=max(abs(d.l),abs(d.h));return cosine(R(l,h));}
I binom(int n,int j){I a=1;for(int i=1;i<=j;i++)a=a*(n-i+1)/i;return a;}
R ref(int n){R a=rat(2),b=rat(1);for(int j=2;j<=n;j++){R c=b-divi(a,8);a=b;b=c;}return rat(8)+times(power(rat(1,2),n),4)+times(n==0?a:b,8);}
int n;R C[4];vector<R> P;R threshold,slope;R a=rat(-39,50),b=rat(13,50);
R fn(R t){R v=(rat(1)+t)*rat(3,4);v.l=max(0LL,v.l);return power(v,n);}
R fd(R t){return times(power((rat(1)+t)*rat(3,4),n-1)*rat(3,4),n);}
R pol(R t){return ((C[3]*t+C[2])*t+C[1])*t+C[0];}
R res(R t){return fn(t)-pol(t);}
void prep(int m,int sn){n=m;slope=rat(sn,1000);R h=b-a,fa=fn(a),fb=fn(b),da=fd(a),db=fd(b);R c2=(fb-fa-da*h)/square(h),c3=(db-da-times(c2*h,2))/square(h);
 C[3]=c3;C[2]=c2-(times(a,2)+b)*c3;C[1]=da-times(a*c2,2)+(square(a)+times(a*b,2))*c3;C[0]=fa-a*da+square(a)*c2-square(a)*b*c3;
 for(int i=1;i<=3;i++)assert(C[i].l>0);
 threshold=divi(ref(n)-(times(C[0],28)-times(C[1],4)+rat(20,3)*C[2]-times(C[3],4))+pol(rat(-1)),6);
 assert((slope*rat(2,3)).l>threshold.h);
 P.clear();R fac=times(power(rat(3,4),n),2);for(int j=0;j<=n/2;j++)P.push_back(times(fac,binom(n,2*j)));P[0]=P[0]-times(C[0],2);P[1]=P[1]-times(C[2],2);
 for(int j=2;j<(int)P.size();j++)assert(P[j].l>0);
}
R evalp(R q,bool deriv){R v(0);for(int j=P.size()-1;j>=(deriv?1:0);j--)v=v*q+(deriv?times(P[j],j):P[j]);return v;}
I poleLB(R q){I m=(q.l+q.h)/2;R v=evalp(R(m),false),d=evalp(R(m),true);I lb=v.l+(d*R(q.l-m,q.h-m)).l;return max(0LL,lb);}
struct Box3{R q,r,x;int dep;};
bool test3(Box3 z){I r1=poleLB(z.q),r2=poleLB(z.r);I lb=dn((W)r1+r2,2)+(slope*(z.x-rat(1,3))).l;if(lb>threshold.h)return true;I co=cp(z.x.h).l;if(co>0){I t=ml(sl(ml(S-z.q.h,S-z.r.h)),co)-root(R(0,mh(z.q.h,z.r.h))).h;
 if(t>b.h)lb+=max(0LL,res(R(t)).l);}return lb>threshold.h;}
bool check3(int m,int sn){prep(m,sn);vector<Box3> st{{R(0,S),R(0,S),R(0,S),0}};long long nodes=0,leaves=0;int md=0;while(!st.empty()){auto z=st.back();st.pop_back();nodes++;if(test3(z)){leaves++;md=max(md,z.dep);continue;}if(nodes>20000000||z.dep>100){cerr<<"INCOMPLETE n="<<n<<" nodes="<<nodes<<" dep="<<z.dep<<endl;return false;}Box3 w=z;z.dep++;w.dep++;int idx=0;I wid=z.q.h-z.q.l; if(z.r.h-z.r.l>wid){idx=1;wid=z.r.h-z.r.l;}if(2*(z.x.h-z.x.l)>wid)idx=2;R* p=idx==0?&z.q:idx==1?&z.r:&z.x;R* q=idx==0?&w.q:idx==1?&w.r:&w.x;I mid=(p->l+p->h)/2;assert(p->l<mid&&mid<p->h);p->h=mid;q->l=mid;st.push_back(w);st.push_back(z);}cout<<"PASS moment "<<n<<" nodes="<<nodes<<" leaves="<<leaves<<" depth="<<md<<endl;return true;}
// Tail: for h <=1/2 use the convexity of (1+sin(alpha))^20 in alpha
// to average the two endpoint latitudes. See accompanying proof.
// F(a,x) = U^20 + V^20 + (20*pi/sqrt(3))*(x-1/3)-2.
R tailSlope;
R tailF(R a,R x){R U=rat(3,4)*(rat(1)+a),V=rat(3,4)*(rat(1)-square(a))*(rat(1)+cosine(x));V.l=max(0LL,V.l);return power(U,20)+power(V,20)+tailSlope*(x-rat(1,3))-rat(2);}
// For a local convexity box, use interval Hessian, checked on a grid.
bool pd(R a,R x){R co=cosine(x),si=sine(x),U=rat(3,4)*(rat(1)+a),V=rat(3,4)*(rat(1)-square(a))*(rat(1)+co);
 R Va=rat(-3,2)*a*(rat(1)+co),Vx=rat(-3,4)*(rat(1)-square(a))*PI*si,Vaa=rat(-3,2)*(rat(1)+co),Vax=rat(3,2)*a*PI*si,Vxx=rat(-3,4)*(rat(1)-square(a))*square(PI)*co;
 R fac=times(power(V,18),380),fac1=times(power(V,19),20);
 R Haa=times(power(U,18)*rat(9,16),380)+fac*square(Va)+fac1*Vaa;
 R Hax=fac*Va*Vx+fac1*Vax,Hxx=fac*square(Vx)+fac1*Vxx;
 Haa=divi(Haa,100); Hax=divi(Hax,100); Hxx=divi(Hxx,100); return Haa.l>0&&(Haa*Hxx-square(Hax)).l>0;}
struct Box2{R a,x;int dep;};
bool checkTail(){tailSlope=times(PI,20)/root(rat(3));assert(power(rat(9,8),20).l>ref(20).h);assert(ref(20).h<rat(12).l);assert((tailSlope*rat(2,3)).l>rat(2).h);
 // Radius .01 rectangle centered at 1/3, outward rounded endpoints.
 R loc=R(rat(97,300).l,rat(103,300).h);assert(loc.l<rat(1,3).l&&loc.h>rat(1,3).h);
 vector<Box2> st{{loc,loc,0}};long long hleaves=0;while(!st.empty()){auto z=st.back();st.pop_back();if(pd(z.a,z.x)){hleaves++;continue;}if(z.dep>=24){cerr<<"INCOMPLETE Hessian"<<endl;return false;}auto w=z;z.dep++;w.dep++;bool k=z.x.h-z.x.l>z.a.h-z.a.l;R &p=k?z.x:z.a,&q=k?w.x:w.a;I m=(p.l+p.h)/2;p.h=m;q.l=m;st.push_back(w);st.push_back(z);}cout<<"PASS tail local Hessian leaves="<<hleaves<<endl;
 st={{R(0,S/2),R(0,S),0}};long long nodes=0,leaves=0;int md=0;while(!st.empty()){auto z=st.back();st.pop_back();nodes++;
 if((z.a.l>=loc.l&&z.a.h<=loc.h&&z.x.l>=loc.l&&z.x.h<=loc.h)||tailF(z.a,z.x).l>0){leaves++;md=max(md,z.dep);continue;}
 // centered Taylor lower bound, first derivatives via interval on box
 I ac=(z.a.l+z.a.h)/2,xc=(z.x.l+z.x.h)/2;R U=rat(3,4)*(rat(1)+z.a),V=rat(3,4)*(rat(1)-square(z.a))*(rat(1)+cosine(z.x));V.l=max(0LL,V.l);
 R ga=times(power(U,19)*rat(3,4)+power(V,19)*rat(-3,2)*z.a*(rat(1)+cosine(z.x)),20);
 R gx=times(power(V,19)*rat(-3,4)*(rat(1)-square(z.a))*PI*sine(z.x),20)+tailSlope;
 R lb=tailF(R(ac),R(xc))+ga*R(z.a.l-ac,z.a.h-ac)+gx*R(z.x.l-xc,z.x.h-xc);
 if(lb.l>0){leaves++;md=max(md,z.dep);continue;}
 if(nodes>20000000||z.dep>100){cerr<<"INCOMPLETE tail nodes="<<nodes<<" dep="<<z.dep<<endl;return false;}auto w=z;z.dep++;w.dep++;bool k=z.x.h-z.x.l>z.a.h-z.a.l;R &p=k?z.x:z.a,&q=k?w.x:w.a;I m=(p.l+p.h)/2;assert(p.l<m&&m<p.h);p.h=m;q.l=m;st.push_back(w);st.push_back(z);}
 cout<<"PASS tail tangent inequality nodes="<<nodes<<" leaves="<<leaves<<" depth="<<md<<endl;return true;}
int main(int argc,char**argv){init();int slopes[]={109,356,749,1292,1985,2823,3799,4903,6127,7459,8891,10413,12017,13695,15439,17243};
 if(argc>1){int j=atoi(argv[1]);if(j==20)return checkTail()?0:1;assert(j>=4&&j<=19);return check3(j,slopes[j-4])?0:1;}
 for(int j=4;j<=19;j++)if(!check3(j,slopes[j-4]))return 1;
 if(!checkTail())return 1;cout<<"PASS: all finite moments 4..19 and tail n>=20"<<endl;return 0;}
