// zero-fixed-point reflection orbit exclusion.
// Exact integer interval arithmetic for the mirror comparison.
// Build: g++ -O3 -std=c++17 this_file.cpp -o cert; ./cert
// Input arguments (optional): a single n in 4..24.
#include <bits/stdc++.h>
using namespace std; using I=long long; using W=__int128_t;
const I S=1LL<<40; const int M=1<<16; const I STEP=S/M;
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

int n; R A,B,C[4],slope,threshold; vector<R> hcoef;
R fn(R t){R v=rat(3,4)*(rat(1)+t);v.l=max(0LL,v.l);return power(v,n);}
R fd(R t){return times(power(rat(3,4)*(rat(1)+t),n-1)*rat(3,4),n);}
R U(R q){return rat(3,2)*(rat(1)-q);}
R unit(R x){return R(max(-S,x.l),min(S,x.h));}
R residue(R t){ // exact Hermite divided-difference polynomial
 R x=rat(3,4)*(rat(1)+unit(t));x.l=max(0LL,x.l);
 R p(0);for(int j=0;j<=(n-4);j++)p=p*x+hcoef[j];
 return square(x-A)*square(x-B)*p;
}
void prep(int m,int a,int b,int sn,int qlo){
 n=m;R aa=rat(a,100),bb=rat(b,100),w=bb-aa; slope=rat(sn,1000);
 R c2=(fn(bb)-fn(aa)-fd(aa)*w)/square(w),c3=(fd(bb)-fd(aa)-times(c2*w,2))/square(w);
 C[0]=fn(aa)-aa*fd(aa)+square(aa)*c2-square(aa)*bb*c3;
 C[1]=fd(aa)-times(aa*c2,2)+(square(aa)+times(aa*bb,2))*c3;
 C[2]=c2-(times(aa,2)+bb)*c3;C[3]=c3;
 for(int i=1;i<=3;i++)assert(C[i].l>0);
 threshold=divi(ref(n)-(times(C[0],28)-times(C[1],4)+rat(20,3)*C[2]-times(C[3],4)),4);
 assert(divi(slope,2).l>threshold.h);
 if(qlo)assert(power(U(rat(qlo,10000)),n).l>ref(n).h);
 A=rat(3,4)*(rat(1)+aa); B=rat(3,4)*(rat(1)+bb);
 hcoef.assign(n-3,R(0));hcoef[0]=rat(1);
 for(auto a:{A,A,B,B})for(int j=1;j<=n-4;j++)hcoef[j]=hcoef[j]+a*hcoef[j-1];
}
struct Box{R q,r,x;int dep;};
R V(R q,R r,R x){return rat(3,4)*(rat(1)+unit(root(q*r)+root((rat(1)-q)*(rat(1)-r))*cosine(x)));}
R fin(Box z){R b=root(z.q*z.r),a=root((rat(1)-z.q)*(rat(1)-z.r))*cosine(z.x);
 return divi(residue(rat(1)-times(z.q,2))+residue(rat(1)-times(z.r,2)),2)+times(residue(a+b)+residue(a-b),2)+slope*(z.x-rat(1,2))-threshold;
}
void split(vector<Box>& st,Box z){Box w=z;z.dep++;w.dep++;int i=0;I wid=z.q.h-z.q.l;if(z.r.h-z.r.l>wid){i=1;wid=z.r.h-z.r.l;}if(z.x.h-z.x.l>wid)i=2;
 R *p=i==0?&z.q:i==1?&z.r:&z.x,*r=i==0?&w.q:i==1?&w.r:&w.x;I mid=(p->l+p->h)/2;assert(p->l<mid&&mid<p->h);p->h=mid;r->l=mid;st.push_back(w);st.push_back(z);}
bool finite(int m,int a,int b,int sn,int qlo){prep(m,a,b,sn,qlo);R h(rat(qlo,10000).l,S);vector<Box> st{{h,h,R(0,S),0}};long long nodes=0,leaves=0;int md=0;I minlb=LLONG_MAX;
 while(!st.empty()){auto z=st.back();st.pop_back();nodes++;R lb=fin(z);if(lb.l>0){leaves++;md=max(md,z.dep);minlb=min(minlb,lb.l);continue;}
 if(nodes>15000000||z.dep>80){cerr<<"INCOMPLETE finite n="<<n<<" nodes="<<nodes<<" dep="<<z.dep<<" q,r,x="<<(double)z.q.l/S<<","<<(double)z.r.l/S<<","<<(double)z.x.l/S<<endl;return false;}
 split(st,z);
 }
 if(n==4)assert(minlb>rat(1,10000000).h);
 cout<<"PASS mirror moment "<<n<<" leaves="<<leaves<<" depth="<<md<<" lower margin="<<(double)minlb/S<<endl;return true;
}
R tailF(Box z){return divi(power(U(z.q),24)+power(U(z.r),24),2)+times(power(V(z.q,z.r,z.x),24),2)+times(PI*(z.x-rat(1,2)),24)-rat(3);}
// Local derivatives of the unclipped V, valid on interior boxes.
void derivatives(Box z,R&v,R g[3],R h[3][3]){
 R a=root(z.q),b=root(z.r),c=root(rat(1)-z.q),d=root(rat(1)-z.r),co=cosine(z.x),si=sine(z.x);
 v=rat(3,4)*(rat(1)+a*b+c*d*co);
 g[0]=rat(3,8)*(b/a-d/c*co);g[1]=rat(3,8)*(a/b-c/d*co);g[2]=-rat(3,4)*c*d*PI*si;
 h[0][0]=-rat(3,16)*(b/power(a,3)+d/power(c,3)*co);h[1][1]=-rat(3,16)*(a/power(b,3)+c/power(d,3)*co);
 h[0][1]=h[1][0]=rat(3,16)*(inv(a*b)+co/(c*d));
 h[0][2]=h[2][0]=rat(3,8)*d/c*PI*si;h[1][2]=h[2][1]=rat(3,8)*c/d*PI*si;h[2][2]=-rat(3,4)*c*d*square(PI)*co;
}
bool pd(Box z){R v,g[3],h[3][3];derivatives(z,v,g,h);R H[3][3];R f=times(power(v,22),2*24*23),f1=times(power(v,23),48);
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)H[i][j]=f*g[i]*g[j]+f1*h[i][j];
 H[0][0]=H[0][0]+times(power(U(z.q),22)*rat(9,8),24*23); H[1][1]=H[1][1]+times(power(U(z.r),22)*rat(9,8),24*23);
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)H[i][j]=divi(H[i][j],1000);
 // Sylvester criterion, exact interval arithmetic
 R d2=H[0][0]*H[1][1]-square(H[0][1]);R d3=H[0][0]*(H[1][1]*H[2][2]-square(H[1][2]))-H[0][1]*(H[0][1]*H[2][2]-H[0][2]*H[1][2])+H[0][2]*(H[0][1]*H[1][2]-H[0][2]*H[1][1]);
 return H[0][0].l>0&&d2.l>0&&d3.l>0;
}
bool tail(){assert(times(PI,12).l>rat(3).h);assert(power(U(rat(26,100)),24).l>ref(24).h);assert(ref(24).h<rat(12).l);
 R l(rat(1,3).l-rat(1,100).h,rat(1,3).h+rat(1,100).h),k(rat(49,100).l,rat(51,100).h);
 vector<Box> st{{l,l,k,0}};long long hleaves=0,nodes=0,leaves=0;int md=0;
 while(!st.empty()){auto z=st.back();st.pop_back();if(pd(z)){hleaves++;continue;}if(z.dep>24){cerr<<"INCOMPLETE tail Hessian"<<endl;return false;}split(st,z);}cout<<"PASS tail Hessian leaves="<<hleaves<<endl;
 R h(rat(26,100).l,S);st={{h,h,R(0,S),0}};
 while(!st.empty()){auto z=st.back();st.pop_back();nodes++;
 if((z.q.l>=l.l&&z.q.h<=l.h&&z.r.l>=l.l&&z.r.h<=l.h&&z.x.l>=k.l&&z.x.h<=k.h)||tailF(z).l>0){leaves++;md=max(md,z.dep);continue;}
 if(z.q.l>=S/10&&z.q.h<=9*S/10&&z.r.l>=S/10&&z.r.h<=9*S/10&&z.q.h-z.q.l<=S/20&&z.r.h-z.r.l<=S/20&&z.x.h-z.x.l<=S/20){R v,g[3],H[3][3];derivatives(z,v,g,H);v.l=max(0LL,v.l);R p=times(power(v,23),48);
 R dq=p*g[0]-times(power(U(z.q),23),18),dr=p*g[1]-times(power(U(z.r),23),18),dx=p*g[2]+times(PI,24);
 I a=(z.q.l+z.q.h)/2,b=(z.r.l+z.r.h)/2,c=(z.x.l+z.x.h)/2;
 R lb=tailF({R(a),R(b),R(c),0})+dq*R(z.q.l-a,z.q.h-a)+dr*R(z.r.l-b,z.r.h-b)+dx*R(z.x.l-c,z.x.h-c);
 if(lb.l>0){leaves++;md=max(md,z.dep);continue;}}
 if(nodes>15000000||z.dep>90){cerr<<"INCOMPLETE tail nodes="<<nodes<<" dep="<<z.dep<<" q,r,x="<<(double)z.q.l/S<<","<<(double)z.r.l/S<<","<<(double)z.x.l/S<<endl;return false;}split(st,z);
 }
 cout<<"PASS tail support inequality leaves="<<leaves<<" depth="<<md<<endl;return true;
}
int main(int argc,char**argv){init();int par[][4]={{-90,21,232,0},{-90,19,772,0},{-90,21,1370,34},{-90,21,2249,650},{-78,20,3413,1080},{-78,20,4598,1396},{-78,20,5872,1637},{-78,10,9857,1826},{-78,10,11497,1979},{-78,10,13125,2104},{-78,10,14733,2208},{-78,20,17873,2296},{-78,10,24577,2371},{-95,0,28595,2436},{-95,0,30482,2493},{-95,-20,41760,2543},{-95,-20,43968,2587},{-90,-30,56076,2627},{-95,-40,69115,2662},{-95,-40,72257,2694}};
 if(argc>1){int j=atoi(argv[1]);if(j==24)return tail()?0:1;assert(j>=4&&j<=23);auto p=par[j-4];return finite(j,p[0],p[1],p[2],p[3])?0:1;}
 for(int j=4;j<=23;j++){auto p=par[j-4];if(!finite(j,p[0],p[1],p[2],p[3]))return 1;}if(!tail())return 1;cout<<"PASS all mirror moments"<<endl;
}

