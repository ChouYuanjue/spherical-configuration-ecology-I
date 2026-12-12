#define FOUR_FIXED
#include "../angular.hpp"
const Mask hints[4]={0,35,8243,275146352827ull};
int test(B c,B r,int depth){
 auto [l,m,p,q,x,d,f]=c;auto [L,M,P,Q,X,D,F]=r;
 if((l-L+m-M>2.078)||l-L>m+M||abs(d)-D+p-P+q-Q>pi-th||x-X>p+P)return 1;
 double z=x+d+f,y=x+d;
 double a=co(l),b=co(m),u=co(p),v=co(q),A=si(l),B0=si(m),U=si(p),V=si(q),Z=X+D+F;
 E t[18]={};double T=-1;
 auto one=[&](int j,double s,B g,double h){
   auto &e=t[j];e.t=s;e.g=g;e.er=h+eps;
   double r0=0;for(int i=0;i<7;i++)r0+=r[i]*abs(g[i]);
   e.lo=max(-1.,s-r0-h-eps);T=max(T,e.lo);
 };
 for(int j=0;j<4;j++){B g{};g[j]=-2*si(2*c[j]);one(j,co(2*c[j]),g,singleLoss(co(2*c[j]),2*r[j]));}
 for(int i:{-1,1}){
   double h=-a*b*co(z)+i*A*B0,G=a*b*si(z);
   double xy=(A*B0*co(z)-i*a*b)*L*M,xz=A*b*si(z)*L*Z,yz=a*B0*si(z)*M*Z;
   one(i==1?4:5,h,{A*b*co(z)+i*a*B0,a*B0*co(z)+i*b*A,0,0,G,G,G},
       tripleLoss(h,-a*b*co(z),xy,xz,yz,L,M,Z));
   auto edge=[&](int j,int k,int t,double angle,double len,int sg,int dx,int dy,int df){
      double C=co(c[k]),S=si(c[k]),h=sg*C*co(angle),g0=-sg*C*si(angle);
      B g{};g[k]=-sg*S*co(angle);g[t]=i*g0;g[4]=dx*g0;g[5]=dy*g0;g[6]=df*g0; 
      one(j+(i==1),h,g,doubleLoss(h,S*si(angle),r[k],len));
   };
   edge(6,0,2,x+i*p,X+P,1,1,0,0);
   edge(8,1,3,f+i*q,F+Q,1,0,0,1);
   edge(10,0,3,y+i*q,X+D+Q,-1,1,1,0);
   edge(12,1,2,d+f+i*p,D+F+P,-1,0,1,1);
   for(int k:{-1,1}){
     double g=si(d+i*(p+k*q));one(14+(k==-1)*2+(i==1),-co(d+i*(p+k*q)),{0,0,i*g,i*k*g,0,g,0},singleLoss(-co(d+i*(p+k*q)),D+P+Q));
   }
 }
 if(T>.53001)return 2;
 {
    if (co(l+L)>.486 && co(l+L)*co(max(0.,p+P-x+X))>.48501)return 2;
    if (co(m+M)>.486 && abs(abs(f)-q)+F+Q<3.12 && co(m+M)*co(min(3.125,abs(abs(f)-q)+F+Q))>.48501) return 2;
    double u=-1,v=-1,w=-1;
    for(int i=0;i<18;i++){
     double s=t[i].lo;for(int j=0;j< ::w[i];j++){if(s>u)swap(s,u);if(s>v)swap(s,v);if(s>w)swap(s,w);s=t[i].lo;}
    }
    if(u+v>.97001||u+v+w>1.39501)return 2;
 }



 double a0=co(l+L)-eps,b0=co(m+M)-eps,u0=co(p+P)-eps,v0=co(q+Q)-eps;
 double a1=co(l-L)+eps,b1=co(m-M)+eps,u1=co(p-P)+eps,v1=co(q-Q)+eps;
 double rr=a0-b1,rrhi=a1-b0;
 double x1=x+X,y1=abs(y)+X+D,z1=abs(z)+Z,f1=abs(f)+F,d1=abs(d)+D;
 double ra=max({abs(a1-v0),abs(a0-v1),abs(b1-u0),abs(b0-u1)});
 bool cube=(max({abs(a-.57735027)+L,abs(b-.57735027)+M,abs(u-.57735027)+P,abs(v-.57735027)+Q,x1,y1,z1})<.02795);
 if(min({a0,b0,u0,v0})>.1){
  double l0=min(sq(a0)+sq(b0),sq(u0)+sq(v0)),l1=max(sq(a1)+sq(b1),sq(u1)+sq(v1));
  double hlin=max(abs(a1-b0+u1-v0),abs(v1-u0-a0+b1));
  double H0=hlin+.5*(x1*x1+y1*y1+z1*z1);
  if(rr>.00001&&rrhi<.399999&&l0>2./3+.25*rrhi*rrhi+eps&&l1<2./3+.75*rr*rr-eps
     &&max({ra,x1,d1})+eps<.20*rr*rr&&max(H0,y1)+eps<.25*rr*rr&&max(z1,f1)+eps<.44*rr*rr)return 3;
  if(min(a0,v0)>.746001&&max(a1,v1)<.816999&&min(b0,u0)>.312001&&max(b1,u1)<.424999
     &&l0>.700001&&l1<.789999&&ra<.034999&&hlin<.044999&&x1<.034999&&d1<.024999
     &&y1<.054999&&f1<.109999&&z1<.129999)return 3;
 }



 Data dc;
 for(int j=0;j<18;j++)dc.ed[j]=make(t[j].t,t[j].g,r,t[j].er);
 double R=a*a+b*b-2./3;
 double H=a-b*co(z)+u*co(x)-v*co(y),K=-b*si(z)+u*si(x)-v*si(y);
 auto ss=[](double x){return si(2*x);}; auto cc=[](double x){return co(2*x);};
 double S=a*a+b*b*cc(z)+cc(p)*cc(x)+cc(q)*cc(y),C=b*b*ss(z)+cc(p)*ss(x)+cc(q)*ss(y);
 B G={A*-1,B0*co(z),-U*co(x),V*co(y),-K,v*si(y)+b*si(z),b*si(z)};
 B J={0,B0*si(z),-U*si(x),V*si(y),H-a,-v*co(y)-b*co(z),-b*co(z)};
 dc.mom[0]=make(H,G,r);dc.mom[1]=make(K,J,r);
 dc.mom[2]=make(R,{-ss(l),-ss(m)},r);
 dc.mom[3]=make(S,{ -ss(l), -ss(m)*cc(z),-2*ss(p)*cc(x),-2*ss(q)*cc(y),-2*C,-2*(C-cc(p)*ss(x)),-2*sq(b)*ss(z)},r);
 dc.mom[4]=make(C,{0,-ss(m)*ss(z),-2*ss(p)*ss(x),-2*ss(q)*ss(y),2*(S-a*a),2*(S-a*a-cc(p)*cc(x)),2*sq(b)*cc(z)},r);
 dc.er[0]=dc.er[1]=.5*(sq(L)+sq(M+Z)+sq(P+X)+sq(Q+X+D));
 dc.er[2]=sq(L)+sq(M);
 dc.er[3]=dc.er[4]=sq(L)+sq(M)+2*M*Z+2*sq(Z)+2*(sq(P+X)+sq(Q+X+D));
 for(int i=0;i<5;i++){
    double m=1/sqrt(i<2?24.:i==2?16.:48.);
    dc.er[i]=dc.er[i]*m+eps;dc.mom[i].b*=m;
    for(double&v:dc.mom[i].v)v*=m;
 }



 dc.cube=cube;
 int k=compare(dc,r,1.4);
 if(k==5&&cube)return 6;
 return k;
}
B iw;
long long stop=14000000;
bool visit(B c,B r,int depth){
 nodes++;dep=max(dep,depth);
 int k=0;
 if(mode!=Read||work.next()){
   proposal=mode==Read ? work.next():0;
   policy=mode==Read ? work.next():0;
   if(mode==Read)policy+=2*work.next();
   k=test(c,r,depth);
   if(mode==Read)assert(k>0&&(k==5||k==6||(proposal==0&&policy==0)));
 }
 if(mode==Emit){
   work.add(k>0);
   if(k>0){
    int hint=(k==5||k==6)?choosePolicy():0;
    work.add(proposal);work.add(hint&1);work.add(hint>>1);
   }
 }
 if(k>0){cnt[k]++;return true;}

 if(depth>173||nodes>stop){
   cout<<"OPEN "<<nodes<<" d="<<depth<<" reason "<<k<<endl;
   for(int j=0;j<7;j++)cout<<(j<4?cos(c[j]):c[j])<<" ";cout<<endl;return false;}
 int j=0;for(int i=1;i<7;i++)if(iw[i]*r[i]>iw[j]*r[j])j=i;
 assert(r[j]>0. && ldexp(r[j],42)>=1.);
 r[j]*=.5;assert(ldexp(r[j],45)==floor(ldexp(r[j],45)));c[j]-=r[j];if(!visit(c,r,depth+1))return false;
 c[j]+=2*r[j];return visit(c,r,depth+1);
}


void prove(){
 iw=B{1.3,1.05,1.4,1.4,.67,.89,.55};
 th=1036./1024;
 dep=0;nodes=0;nLP=0;nIt=0;
 fill(cnt,cnt+120,0);
 B lo={th/2,th/2,th/2,th/2,0,2*th-pi,-pi};
 B hi={pi/2,pi/2,pi-1.5*th,pi-1.5*th,pi-1.5*th,pi-2*th,pi},c,r;
 for(int i=0;i<7;i++){c[i]=(lo[i]+hi[i])*.5;r[i]=(hi[i]-lo[i])*.5;}
 if(!visit(c,r,0))exit(1);

 cout<<"nodes "<<nodes<<" depth "<<dep<<" LP "<<nLP<<" cuts tested "<<nIt<<endl;
 long long k=0;for(int i=1;i<=6;i++){cout<<i<<" "<<cnt[i]<<endl;k+=cnt[i];}
 assert(2*k==nodes+1);
}
int main(int argc,char**argv){
 if(argc==3&&string(argv[1])=="--emit"){
   mode=Emit;trace.open(argv[2],ios::binary);assert(trace);
 }else if(argc==3&&string(argv[1])=="--check"){
   mode=Read;
   ifstream fin(argv[2],ios::binary);assert(fin);
   input.assign(istreambuf_iterator<char>(fin),istreambuf_iterator<char>());
   assert(!fin.bad());
 }else assert(argc==1);
 pre();

 prove();
 if(mode==Read){work.pad();assert(work.bit==8*input.size());}
 if(mode==Emit)emit(work);
 cout<<"Shifted heights "<<trials<<endl;
 if(mode==Emit){trace.close();assert(trace);}
 cout<<"PASS"<<endl;
}
