// Specialized interval branch-and-bound for the 7-point half-turn class.
// IEEE-754 binary64, round-to-nearest; outward one-ulp per basic op.
// No exp/trig lib calls: soft energy bounded by Taylor p9 and even cosh polynomial.
#include <cmath>
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <iomanip>
#include <fstream>
#include <string>
#include <limits>
using namespace std;
const double INF=numeric_limits<double>::infinity();
double dn(double a){return nextafter(a,-INF);} double up(double a){return nextafter(a,INF);}
struct I{double l,h; I(double x=0):l(x),h(x){} I(double a,double b):l(a),h(b){} };
I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};} I operator-(I a,I b){return {dn(a.l-b.h),up(a.h-b.l)};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,I b){double t[]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h};return {dn(*min_element(t,t+4)),up(*max_element(t,t+4))};}
I operator/(I a,I b){if(b.l<=0&&b.h>=0)return {-INF,INF};return a*I(dn(1/b.h),up(1/b.l));}
I sq(I a){return {a.l<=0&&a.h>=0?0:dn(min(a.l*a.l,a.h*a.h)),up(max(a.l*a.l,a.h*a.h))};}
I rt(I a){return {a.l<=0?0:dn(sqrt(a.l)),up(sqrt(max(0.,a.h)))};}
I rat(int a,int b){return I(a)/I(b);} I clamp(I a,double l,double h){return {max(a.l,l),min(a.h,h)};}
// On [-1,1], p9<=2 exp(t/2). Evaluate at lower bound using Horner.
I p9(I t){I x=t/I(2),p(1);for(int k=9;k>=1;k--) p=I(1)+x*p/I(k);return I(2)*p;}
I elow(I t){return p9(I(max(-1.,t.l)));}
// 8 exp(s/2) cosh(d/2), lower bound via monotonicity in s,d and positive even terms.
I pairlow(I s,double d){I x=sq(I(max(0.,d))/I(2));I c=I(1)+x/I(2)+sq(x)/I(24)+sq(x)*x/I(720)+sq(sq(x))/I(40320);return I(4)*elow(s)*c;}
struct B{array<I,3> a;int dep=0;};
#ifndef CAP_NUM
#define CAP_NUM 222001
#define CAP_DEN 1000000
#endif
I Q=rat(CAP_NUM,CAP_DEN),T=rat(395959,10000);
// rigorous global Taylor lower envelope, at t in [-1,1]
// 2e^(t/2)>=2+t + (t^2/4 - |t|^3/24 ...); use energy directly below.
int test(B &b,double &lb){
 auto a=b.a;
 // order by relabeling, include equal heights
 if(a[0].l>a[1].h||a[1].l>a[2].h)return 1;
 a[0].h=min(a[0].h,a[1].h);a[1].l=max(a[1].l,a[0].l);a[1].h=min(a[1].h,a[2].h);a[2].l=max(a[2].l,a[1].l);
 for(auto x:a)if(x.l>x.h)return 1;
 b.a=a;
 I r[3];for(int i=0;i<3;i++)r[i]=rt(I(1)-sq(a[i]));
 int i1[]={0,0,1},i2[]={1,2,2};I s[3],p[3];double c[3];
 for(int e=0;e<3;e++){int i=i1[e],j=i2[e];s[e]=a[i]*a[j];p[e]=r[i]*r[j];I d=(Q-s[e])/p[e];if(d.h<0)return 2;c[e]=min(1.,max(0.,d.h));}
 // For 3 planar lines, det=0 yields sum c_i^2+2*c0*c1*c2 >=1.
 I det=sq(I(c[0]))+sq(I(c[1]))+sq(I(c[2]))+I(2)*I(c[0])*I(c[1])*I(c[2]);if(det.h<1)return 2;
 double d[3],clo[3];
 for(int e=0;e<3;e++){int j=(e+1)%3,k=(e+2)%3;I u=rt(I(1)-sq(I(c[j])))*rt(I(1)-sq(I(c[k])))-I(c[j])*I(c[k]);clo[e]=max(0.,u.l);d[e]=max(0.,(p[e]*I(clo[e])).l);}
 I E(0);for(int i=0;i<3;i++)E=E+I(2)*elow(a[i])+elow(I(2)*sq(a[i])-I(1));for(int e=0;e<3;e++) E=E+pairlow(s[e],d[e]);
 lb=E.l;if(lb>T.h)return 3;
 // Joint deficit budget from planar determinant: sum (c_i^2-d_i^2) plus product loss <= F(c).
 // Pair energy derivative wrt d_i^2 <= exp(s/2)*p^2 * sinh(p*c/2)/(p*c/2).
 // exp(s/2) <= p9(s)/2 + Taylor remainder <= p9(s)/2+1e-9 (s in [-1,1]).
 I base(0);for(int i=0;i<3;i++)base=base+I(2)*elow(a[i])+elow(I(2)*sq(a[i])-I(1));
 double W=0;for(int e=0;e<3;e++){
   base=base+pairlow(s[e],max(0.,(p[e]*I(c[e])).l));
   I x=sq(p[e]*I(c[e])/I(2)); // x<=1/4, sinhc <= 1+x/6+x^2/120+... <=1+x/6+x^2/100
   I factor=I(1)+x/I(6)+sq(x)/I(100);
   I w=(p9(I(min(1.,s[e].h)))/I(2)+rat(1,1000000000))*sq(p[e])*factor;
   int j=(e+1)%3,k=(e+2)%3;I rho=I(1);if(c[e]>0)rho=rho+I(clo[j])*I(clo[k])/I(c[e]);
   W=max(W,(w/rho).h);
 }
 I EE=base-I(W)*I(max(0.,dn(det.l-1)),max(0.,up(det.h-1)));lb=max(lb,EE.l);if(lb>T.h)return 3;
 // Lower bound via common first and second moments, independent of angle variables.
 // p9 Legendre coefficients computed elsewhere; optional future cuts.
 return 0;
}
int main(int argc,char**argv){long long limit=argc>1?stoll(argv[1]):1000000;string prefix=argc>2?argv[2]:"halfturn28";vector<B> stack;double R=rt((I(1)+Q)/I(2)).h;stack.push_back({{I(-R,Q.h),I(-R,Q.h),I(-R,Q.h)},0});long long counts[4]={0};long long visited=0;double minMargin=INF;int maxdepth=0;vector<B> unresolved;
 // Optional input frontiers: text with exact binary64 hexfloat endpoints is not portable in iostream, use decimal 17-digit roundtrip.
 if(argc>3){stack.clear();ifstream f(argv[3]);B b;while(f>>b.dep>>b.a[0].l>>b.a[0].h>>b.a[1].l>>b.a[1].h>>b.a[2].l>>b.a[2].h)stack.push_back(b);}
 while(!stack.empty()&&visited<limit){B b=stack.back();stack.pop_back();visited++;double lb=0;int k=test(b,lb);counts[k]++;maxdepth=max(maxdepth,b.dep);if(k){if(k==3)minMargin=min(minMargin,dn(lb-T.h));continue;}int v=0;for(int j=1;j<3;j++)if(b.a[j].h-b.a[j].l>b.a[v].h-b.a[v].l)v=j;double m=(b.a[v].l+b.a[v].h)/2;if(b.dep>=90||!(m>b.a[v].l&&m<b.a[v].h)){unresolved.push_back(b);continue;}B c=b;b.a[v].h=m;c.a[v].l=m;b.dep++;c.dep++;stack.push_back(c);stack.push_back(b);}
 stack.insert(stack.end(),unresolved.begin(),unresolved.end());ofstream f(prefix+"_frontier.txt");f<<setprecision(17);for(auto b:stack)f<<b.dep<<" "<<b.a[0].l<<" "<<b.a[0].h<<" "<<b.a[1].l<<" "<<b.a[1].h<<" "<<b.a[2].l<<" "<<b.a[2].h<<"\n";cout<<setprecision(17)<<"visited "<<visited<<" split "<<counts[0]<<" order "<<counts[1]<<" planar "<<counts[2]<<" energy "<<counts[3]<<" frontier "<<stack.size()<<" depth "<<maxdepth<<" minMargin "<<minMargin<<"\n";
 return 0;
}
