#include "comparison.hpp"
constexpr double pi=3217./1024; // rational upper bound for pi in domain constraints only
constexpr double eps=2.e-9; // additive enclosure on edge and normalized moment formulas
double th;
double cube6(double x){return x*x*x/6.;}
double trig(double t,int phase){
 int j=int(nearbyint(t*.63661977236758134));
 double x=t-j*1.57079632679489661923;
 assert(abs(j)<=8 && abs(x)<=.79);
 double z=x*x; int m=(j+phase+12)%4;
 double v=(m&1)?
   x*(1+z*(-1./6+z*(1./120+z*(-1./5040+z*(1./362880+z*(-1./39916800+
       z*(1./6227020800+z*(-1./1307674368000+z/355687428096000.)))))))):
   1+z*(-1./2+z*(1./24+z*(-1./720+z*(1./40320+z*(-1./3628800+
       z*(1./479001600+z*(-1./87178291200+z/20922789888000.)))))));
 return (m==1||m==2)?-v:v;
}
double co(double x){return trig(x,0);}
double si(double x){return trig(x,-1);}
struct E{double t,lo,er; B g;};

// The linear, two-angle and three-angle terms use the same loss bounds.
// All trig factors (including a possible overall sign on cos psi and sin psi)
// are evaluated at the box centre.
double singleLoss(double t,double width){
 return .5*sq(width)*clamp(t+width/3.,0.,1.);
}
double doubleLoss(double t,double mixed,double r,double s){
 return min(.5*sq(r+s),.5*(sq(r)+sq(s))*max(0.,t)+r*s*abs(mixed)+cube6(r+s));
}
double tripleLoss(double t,double first,double xy,double xz,double yz,double r,double s,double w){
 double diag=.5*(sq(r)+sq(s))*max(0.,t)+.5*sq(w)*max(0.,first);
 double cross=max(xy+abs(xz+yz),-xy+abs(xz-yz));
 return min(.5*sq(r+s+w),diag+cross+cube6(r+s+w));
}
