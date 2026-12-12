#include "../angular.hpp"
const Mask hints[4]={0,35,8243,275146352827ull};
int test(B c,B r,int depth){
 // (alpha, l0,l+,l-,t,phi+,phi-)
 auto [a,l,p,q,x,y,z]=c; auto [A,L,P,Q,X,Y,Z]=r;
 if(x-X>a+A||x-X+a-A>pi||min(y+Y,z+Z)<a-A||y+Y+z+Z<pi-1e-5
    ||y-Y+z-Z>2*pi||max(y-Y,z-Z)>pi+a+A)return 1;
 E t[16]={};double T=-1;
 auto one=[&](int j,double s,B g,double h){
   auto &e=t[j];e.t=s;e.g=g;e.er=h+eps;
   double r0=0;for(int i=0;i<7;i++)r0+=r[i]*abs(g[i]);
   e.lo=max(-1.,s-r0-h-eps);T=max(T,e.lo);
 };
 double cs[7],sn[7];for(int i=0;i<7;i++){cs[i]=co(c[i]);sn[i]=si(c[i]);}
 for(int j=0;j<4;j++){B g{};g[j]=-2*si(2*c[j]);one(j,co(2*c[j]),g,singleLoss(co(2*c[j]),2*r[j]));}
 for(int i=1;i<=3;i++){
   for(int k:{-1,1}){
     double h=c[i+3]+k*a, W=r[i+3]+A,u=cs[i]*co(h),s=sn[i],v=cs[i];
     B g{}; g[0]=-k*v*si(h); g[i]=-s*co(h);g[i+3]=-v*si(h);
     one(4+2*(i-1)+(k==1),u,g,doubleLoss(u,s*si(h),r[i],W));
   }
   for(int j=i+1;j<=3;j++){
    int sign=(j==3?1:-1);
    double h=c[i+3]+sign*c[j+3],W=r[i+3]+r[j+3],C=co(h),S=si(h);
    double u=cs[i],v=cs[j],s=sn[i],t0=sn[j];
    for(int k:{-1,1}){
      B g{};g[i]=-s*v*C+k*u*t0;g[j]=-u*t0*C+k*s*v;
      g[i+3]=-u*v*S;g[j+3]=sign*g[i+3];
      double tv=u*v*C+k*s*t0, md=s*t0*C+k*u*v;
      double xy=-md*r[i]*r[j],xz=-s*v*S*r[i]*W,yz=-u*t0*S*r[j]*W;
      double er=tripleLoss(tv,u*v*C,xy,xz,yz,r[i],r[j],W);
      one(10+(i+j-3)*2+(k==1),tv,g,er);
    }
   }
 }
 if(T>.53001)return 2;
 for(int i=4;i<16;i++)if(t[i].lo>.48501)return 2;
 double C=cs[0],U=cs[1]*cs[4],b=-cs[2]*cs[5],d=-cs[3]*cs[6],m=cs[2]*sn[5],n=cs[3]*sn[6];
 double h=cs[1]*sn[4],bu=(b+d)*.5,mu=(m+n)*.5;
 double H=C+U-b-d,K=h+m-n;
 double D=C*C+U*U+b*b+d*d-4./3;
 double E=sq(sn[0])+h*h+m*m+n*n-4./3;
 double V=U*h-b*m+d*n;
 Data dc;
 for(int j=0;j<16;j++)dc.ed[j]=make(t[j].t,t[j].g,r,t[j].er);
 // complex first and second moments
 B GH{},GK{},GR{},GS{},GC{};
 GH[0]=-sn[0];GS[0]=-2*si(2*a);
 double eH=.5*A*A,eR=0,eS=2*A*A;
 for(int i=1;i<=3;i++){
   int sg=(i==3?-1:1);
   double v=cs[i],w=sn[i],co0=cs[i+3],si0=sn[i+3],C2=co(2*c[i+3]),S2=si(2*c[i+3]);
   GH[i]=-w*co0; GH[i+3]=-v*si0;GK[i]=-sg*w*si0;GK[i+3]=sg*v*co0;
   GR[i]=-2*v*w;
   GS[i]=-2*v*w*C2; GS[i+3]=-2*v*v*S2;
   GC[i]=-sg*2*v*w*S2; GC[i+3]=sg*2*v*v*C2;
   eH+=.5*sq(r[i]+r[i+3]);eR+=sq(r[i]);eS+=sq(r[i])+2*r[i]*r[i+3]+2*sq(r[i+3]);
 }
 dc.mom[0]=make(H,GH,r);dc.mom[1]=make(K,GK,r);
 dc.mom[2]=make(D+E,GR,r);dc.mom[3]=make(D-E,GS,r);dc.mom[4]=make(2*V,GC,r);
 dc.er[0]=dc.er[1]=eH;dc.er[2]=eR;dc.er[3]=dc.er[4]=eS;
 for(int i=0;i<5;i++){
    double scale=1/sqrt(i<2?24.:i==2?16.:48.);
    dc.er[i]=dc.er[i]*scale+eps;dc.mom[i].b*=scale;
    for(double&v:dc.mom[i].v)v*=scale;
 }

 // Projection bounds. For large boxes do not attempt to certify the region.
 if(depth>=25){
    double avA=A*min(1.,sn[0]+A)+eps;
    double avU=L*min(1.,sn[1]+L)+X*min(1.,abs(sn[4])+X)+eps;
    double avh=L*min(1.,abs(sn[4])+X)+X*min(1.,abs(cs[1])+L)+eps;
    double avb=0,avm=0;
    for(int i=2;i<=3;i++){
     double a=min(1.,abs(sn[i])+r[i]),b=min(1.,abs(cs[i])+r[i]),e=min(1.,abs(sn[i+3])+r[i+3]),f=min(1.,abs(cs[i+3])+r[i+3]);
     avb+=.5*(r[i]*a*f+r[i+3]*b*e)+eps;
     avm+=.5*(r[i]*a*e+r[i+3]*b*f)+eps;
    }
    if(bu>.466+avb&&bu<.614-avb){
      double ma=max({abs(h)+avh,.5*abs(b-d)+avb,.5*abs(m-n)+avm});
      double mb=max({abs(bu-C)+avb+avA,abs(bu-U)+avb+avU,abs(mu-sqrt((1-bu*bu)/2))+avm+.56*avb});
      if(ma<.029999&&mb<.079999&&abs(H)+avA+avU+2*avb<.049999&&abs(mu-sqrt((1-bu*bu)/2))+avm+.56*avb<.034999){
        double TB=-1;
        for(int i=0;i<16;i++){
           double ub=t[i].t+((i<4)?2*sq(r[i]):(i<10? .5*sq(r[1+(i-4)/2]+r[4+(i-4)/2]+r[0]) : .5*sq(r[(i<14)?1:2]+r[i<12?2:3]+r[i<14?4:5]+r[i<12?5:6])))+eps;
           for(int j=0;j<7;j++)ub+=abs(t[i].g[j])*r[j];
           TB=max(TB,ub);
        }
        if(TB<.369999)return 3;
      }
    }
 }

 return compare(dc,r,1.4);
}
struct Job {B c,r;};
struct Totals {long long n,lp,it,v[7],nalt;int d;bool ok;};
vector<Job> pending;
void saveStats(Totals& p,bool ok){
 p.ok=ok;p.nalt=trials;p.n=nodes;p.d=dep;p.lp=nLP;p.it=nIt;
 for(int j=1;j<=6;j++)p.v[j]=cnt[j];
}
void resetStats(){
 trials=0;dep=0;nodes=0;nLP=0;nIt=0;fill(cnt,cnt+120,0);
}
thread_local bool collecting=false;
double iw[]={1.,1.,1.,1.,.85,.82,.82};
long long stop=40000000;
bool visit(B c,B r,int depth){
 if(depth==34&&collecting){pending.push_back({c,r});return true;}
 nodes++;dep=max(dep,depth);int k=-1;
 bool evaluate=(mode!=Read || work.next());
 if(evaluate){
   proposal=mode==Read ? work.next():0;
   policy=mode==Read ? work.next():0;
   if(mode==Read)policy+=2*work.next();
   k=test(c,r,depth);
   if(mode==Read)assert(k>0&&(k==5||(proposal==0&&policy==0)));
 }
 if(mode==Emit){work.add(k>0);if(k>0){
    int h=k==5?choosePolicy():0;
    work.add(proposal);work.add(h&1);work.add(h>>1);
   }}
 if(k>0){cnt[k]++;return true;}

 if(depth>110||nodes>stop){
   cout<<"OPEN "<<nodes<<" d="<<depth<<" reason "<<k<<endl;
   for(int j=0;j<7;j++)cout<<(j<4?cos(c[j]):c[j])<<" ";cout<<endl;return false;}
 int j=0;for(int i=1;i<7;i++)if(iw[i]*r[i]>iw[j]*r[j])j=i;
 assert(r[j]>0. && ldexp(r[j],42)>=1.);
 r[j]*=.5;assert(ldexp(r[j],45)==floor(ldexp(r[j],45)));c[j]-=r[j];if(!visit(c,r,depth+1))return false;
 c[j]+=2*r[j];return visit(c,r,depth+1);
}

void prove(){
 th=1034./1024;
 trials=0;dep=0;nodes=0;nLP=0;nIt=0;
 fill(cnt,cnt+120,0);
 B lo={th/2,th/2,th/2,th/2,0,th/2,th/2};
 B hi={pi-th/2,pi/2,pi/2,pi/2,pi/2,2*pi-th/2,2*pi-th/2},c,r;
 for(int i=0;i<7;i++){c[i]=(lo[i]+hi[i])*.5;r[i]=(hi[i]-lo[i])*.5;}
 work=Bits{};work.bit=pos;
 pending.clear();collecting=true;
 if(!visit(c,r,0))exit(1);
 collecting=false;
 int n0=int(pending.size());vector<Totals> parts(n0+1);
 saveStats(parts[n0],true);
 vector<Bits> tr(n0);
 vector<size_t> ends(n0);
 if(mode==Emit)emit(work);
 if(mode==Read){
   work.pad();
   for(int i=0;i<n0;i++){tr[i].bit=work.bit;ends[i]=skip(work);}
   pos=work.bit;
 }
 work=Bits{};
 #pragma omp parallel for schedule(dynamic,1) num_threads(3)
 for(int i=0;i<n0;i++){
  assert(fegetround()==FE_TONEAREST);
  collecting=false;resetStats();
  const auto &job=pending[i];
  work=std::move(tr[i]);
  saveStats(parts[i],visit(job.c,job.r,34));
  if(mode==Read){work.pad();assert(work.bit==ends[i]);}
  tr[i]=std::move(work);
 }
 resetStats();
 if(mode==Emit)for(const auto &v:tr)emit(v);
 for(const auto &p:parts){
   trials+=p.nalt;
   if(!p.ok)exit(1);
   nodes+=p.n;dep=max(dep,p.d);nLP+=p.lp;nIt+=p.it;
   for(int j=1;j<=6;j++)cnt[j]+=p.v[j];
 }
 cout<<"Shifted heights "<<trials<<endl;
 cout<<"Subtrees "<<n0<<endl;
 cout<<"Combined"<<" nodes "<<nodes<<" depth "<<dep<<" LP "<<nLP<<" cuts tested "<<nIt<<endl;
 long long k=0;
 for(int i=1;i<=6;i++){cout<<i<<" "<<cnt[i]<<endl;k+=cnt[i];}
 assert(2*k==nodes+1 && (!cnt[6]));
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
 if(mode==Read)assert(pos==8*input.size());
 if(mode==Emit){trace.close();assert(trace);}
 cout<<"PASS"<<endl;
}
