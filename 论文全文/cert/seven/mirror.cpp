// Mirror-symmetric seven-point cap lower bound: branch only on normal components.
// Angular variables are eliminated through a difference-bound polytope and exact-sign transport dual.
#define main halfturn_unused_main
#include "halfturn.cpp"
#undef main
#include <numeric>
I PI(3.1415926535897931,3.1415926535897936); // strict enclosure of pi
// cos(pi*x) for exact binary64 x. Use reduction by exact integers then Taylor at |arg|<=pi/2.
I cp(double x){
 x=fmod(x,2.);if(x<0)x=-x;if(x>1)x=2-x;bool neg=x>.5;if(neg)x=1-x;
 I y=sq(PI*I(x)),p(1); // alternating sum degree 20, even final term; tail <= 2^-54
 for(int k=10;k>=1;k--)p=I(1)-y*p/I((2*k)*(2*k-1));
 I v=p+I(-0x1p-54,0x1p-54);v=clamp(v,-1,1);return neg?-v:v;
}
I cospi(I x){
 // All arguments used below in [-2,2]; exact endpoint monotonic intervals.
 if(x.h-x.l>=2)return {-1,1};I a=cp(x.l),b=cp(x.h);double l=min(a.l,b.l),h=max(a.h,b.h);
 for(int k=-3;k<=3;k++)if(x.l<=k&&k<=x.h){if(k%2)l=-1;else h=1;}return {l,h};
}
I sinpi(I x){return cospi(I(.5)-x);}
I fh(I t){ // bounds 2 exp(t/2) at physically possible t in [-1,1]
 t=clamp(t,-1,1);if(t.l>t.h)throw runtime_error("empty physical chord");return {p9(I(t.l)).l,(p9(I(t.h))+rat(1,1000000000)).h};
}
double amin(double c){if(c>=1)return 0; if(c<-1)return 2;double a=max(0.,acos(c)/3.141592653589793-1e-12);if(a<=1&&cp(a).l>=c)return a;
 // No trust in acos: verify proposal, fall back to binary bisection.
 double l=0,h=1;for(int k=0;k<45;k++){double m=(l+h)/2;if(cp(m).l>=c)l=m;else h=m;}return l;
}
double amax(double c){if(c<=-1)return 1;if(c>=1)return 0;double a=min(1.,acos(c)/3.141592653589793+1e-12);if(a>=0&&cp(a).h<=c)return a;double l=0,h=1;for(int k=0;k<45;k++){double m=(l+h)/2;if(cp(m).h<=c)h=m;else l=m;}return h;}
struct Aff{I v;array<I,3> g{};};
Aff operator+(Aff a,Aff b){Aff c;c.v=a.v+b.v;for(int i=0;i<3;i++)c.g[i]=a.g[i]+b.g[i];return c;}
Aff operator*(I w,Aff a){Aff c;c.v=w*a.v;for(int i=0;i<3;i++)c.g[i]=w*a.g[i];return c;}
// Evaluate the combined radial derivative AFTER adding all angular transport terms.
double evalaff(Aff a,const array<I,3>&dx){I v=a.v;for(int i=0;i<3;i++)v=v+a.g[i]*dx[i];return v.l;}
double transaff(array<long long,5> c,const Aff D[5][5],int n,Aff base,const array<I,3>&dx){
 bool any=false;double best=-INF;
 for(int i=0;i<n;i++)if(c[i]<0)for(int j=0;j<n;j++)if(c[j]>0){any=true;long long w=min(-c[i],c[j]);auto cc=c;cc[i]+=w;cc[j]-=w;best=max(best,transaff(cc,D,n,base+(-I(double(w))/I(100000000))*D[j][i],dx));}
 return any?best:evalaff(base,dx);
}
struct MB{array<I,3> b;int dep=0;};
struct Order{string types;int n,k;vector<vector<double>> seeds;};
// For affine angular objective sum c_j theta_j with exact integer coefficients summing zero,
// each assignment of positive demand to negative supply yields a rigorous lower bound.
// Maximize over all greedy saturating transport paths (small n<=5).
double transport(array<long long,5> c,const double D[5][5],int n){
 bool any=false;double best=-INF;
 for(int i=0;i<n;i++)if(c[i]<0)for(int j=0;j<n;j++)if(c[j]>0){
  any=true;long long w=min(-c[i],c[j]);auto cc=c;cc[i]+=w;cc[j]-=w;
  // theta_j-theta_i >= -D[j][i]. Scale is 1e8 exactly.
  double a=(I(double(w))/I(100000000)*I(-D[j][i])).l;
  best=max(best,dn(a+transport(cc,D,n)));
 }
 return any?best:0;
}
I epair(I p,I c,I cs,int mult){I s=p*cs;return I(mult)/I(2)*(fh(s+c)+fh(s-c));}
// Lower graph Laplacian of total angular Hessian, with the common rotation removed.
// This retains positive cross-edge curvature rather than discarding it edge by edge.
bool angularPD(int n,I b[5],I r[5],int w[5],const double D[5][5],const vector<double>&seed){
 I H[4][4]{};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  I z=I(seed[j])-I(seed[i]);I d(min(-D[j][i],z.l),max(D[i][j],z.h));I p=r[i]*r[j],c=b[i]*b[j],cs=cospi(d);
  I h=epair(p,c,cs,w[i]*w[j])*sq(PI)*(sq(p)*(I(1)-sq(cs))/I(4)-p*cs/I(2));I a(h.l);
  if(i>0){H[i-1][i-1]=H[i-1][i-1]+a;H[i-1][j-1]=H[i-1][j-1]-a;H[j-1][i-1]=H[j-1][i-1]-a;}H[j-1][j-1]=H[j-1][j-1]+a;
 }
 for(int k=0;k<n-1;k++){if(H[k][k].l<=0)return false;for(int i=k+1;i<n-1;i++)for(int j=k+1;j<n-1;j++)H[i][j]=H[i][j]-H[i][k]*H[k][j]/H[k][k];}
 return true;
}
vector<double> projectseed(int n,const double D[5][5],const vector<double>&seed){
 vector<double> a(n);if(seed.empty()){for(int j=0;j<n;j++)a[j]=(D[0][j]-D[j][0])/2;}
 else for(int j=0;j<n;j++){a[j]=INF;for(int i=0;i<n;i++)a[j]=min(a[j],seed[i]+D[i][j]);}
 double z=a[0];for(auto &v:a)v-=z;return a;
}
int mt(const Order &o,MB &box,double &LB){
 if(o.k==2){if(box.b[0].l>box.b[1].h)return 2;box.b[0].h=min(box.b[0].h,box.b[1].h);box.b[1].l=max(box.b[1].l,box.b[0].l);}
 int n=o.n;I b[5],r[5];int w[5],idx[5],k=0;for(int i=0;i<n;i++){w[i]=o.types[i]=='P'?2:1;idx[i]=w[i]==2?k:-1;b[i]=w[i]==2?box.b[k++]:I(0);r[i]=rt(I(1)-sq(b[i]));}
 // frame lower bound by normal-axis component; use exact rational Legendre constants p9.
 I fn(0);for(int i=0;i<n;i++)fn=fn+I(w[i])*sq(b[i]);I L=I(39.52629104425877)+rat(9,8)*rat(2167177,12773376)*sq(fn-rat(7,3));if(L.l>T.h)return 1;
 double D[5][5]{};int path[5][5][5][5]{};for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  // For two paired orbits the cap quotient is strictly decreasing in both normals (q< b_i b_j).
  I c;if(w[i]==2&&w[j]==2){I bi(b[i].l),bj(b[j].l);c=(Q-bi*bj)/(rt(I(1)-sq(bi))*rt(I(1)-sq(bj)));}
  else if(w[i]==2||w[j]==2){I bi(w[i]==2?b[i].h:b[j].h);c=Q/rt(I(1)-sq(bi));}else c=Q;
  if(c.h<-1)return 2;double a=amin(c.h);D[i][j]=up(2-a);D[j][i]=-a;path[i][j][i][j]=1;path[j][i][j][i]=1;
 }
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++){double u=up(D[i][k]+D[k][j]);if(u<D[i][j]){D[i][j]=u;for(int a=0;a<n;a++)for(int b=0;b<n;b++)path[i][j][a][b]=path[i][k][a][b]+path[k][j][a][b];}}
 for(int i=0;i<n;i++)if(D[i][i]<0)return 2;
 // Direct energy and first moment lower bounds.
 I E(0),Sx(0),Sy(0);for(int i=0;i<n;i++){if(w[i]==2)E=E+fh(I(1)-I(2)*sq(b[i]));I th(-D[i][0],D[0][i]);Sx=Sx+I(w[i])*r[i]*cospi(th);Sy=Sy+I(w[i])*r[i]*sinpi(th);}
 I lm=L+rat(349215329,340623360)/I(2)*(sq(Sx)+sq(Sy));if(lm.l>T.h)return 1;
 I base=E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  I d(-D[j][i],D[i][j]);if(d.l>d.h)return 2;E=E+epair(r[i]*r[j],b[i]*b[j],cospi(d),w[i]*w[j]);
 }
 LB=E.l;if(LB>T.h)return 3;
 // Parametric angular dual: retain correlation between radial changes in energy and cap angles.
 if(n==5 && max(box.b[0].h-box.b[0].l,box.b[1].h-box.b[1].l)<.02){
  I bc[5],rc[5];array<I,3> dx{};for(int i=0;i<n;i++){bc[i]=I((b[i].l+b[i].h)/2);rc[i]=rt(I(1)-sq(bc[i]));if(idx[i]>=0)dx[idx[i]]=b[i]-bc[i];}
  Aff raw[5][5],AD[5][5];bool ok=true;
  for(int i=0;i<n&&ok;i++)for(int j=i+1;j<n&&ok;j++){
   I cb=(Q-b[i]*b[j])/(r[i]*r[j]),cc=(Q-bc[i]*bc[j])/(rc[i]*rc[j]);if(cb.l<=-1||cb.h>=1||cc.l<=-1||cc.h>=1){ok=false;break;}
   I alpha(amin(cc.h),amax(cc.l));if(alpha.l>alpha.h){ok=false;break;}
   raw[i][j].v=I(2)-alpha;raw[j][i].v=-alpha;
   I den=PI*rt(I(1)-sq(cb));if(den.l<=0){ok=false;break;}
   if(idx[i]>=0){I cprime=(Q*b[i]-b[j])/(r[i]*sq(r[i])*r[j]);raw[i][j].g[idx[i]]=raw[j][i].g[idx[i]]=cprime/den;}
   if(idx[j]>=0){I cprime=(Q*b[j]-b[i])/(r[j]*sq(r[j])*r[i]);raw[i][j].g[idx[j]]=raw[j][i].g[idx[j]]=cprime/den;}
  }
  if(ok){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(path[i][j][a][b])AD[i][j]=AD[i][j]+I(path[i][j][a][b])*raw[a][b];
   Aff BE;for(int i=0;i<n;i++)if(idx[i]>=0){BE.v=BE.v+fh(I(1)-I(2)*sq(bc[i]));BE.g[idx[i]]=BE.g[idx[i]]-I(2)*b[i]*fh(I(1)-I(2)*sq(b[i]));}
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    I cs=cospi(I(-D[j][i],D[i][j])),p=r[i]*r[j],c=b[i]*b[j],s=p*cs;I fp=fh(s+c)/I(2),fm=fh(s-c)/I(2),mult=I(w[i]*w[j])/I(2);
    if(idx[i]>=0)BE.g[idx[i]]=BE.g[idx[i]]+mult*((fp+fm)*(-b[i]*r[j]/r[i]*cs)+(fp-fm)*b[j]);
    if(idx[j]>=0)BE.g[idx[j]]=BE.g[idx[j]]+mult*((fp+fm)*(-b[j]*r[i]/r[j]*cs)+(fp-fm)*b[i]);
   }
   vector<vector<double>> ss=o.seeds;ss.push_back({});
   for(auto &seed:ss){Aff C=BE;array<long long,5> co{};auto ref=projectseed(n,D,seed);bool convex=angularPD(n,bc,rc,w,D,ref);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
     I d(-D[j][i],D[i][j]);double z=convex?ref[j]-ref[i]:(seed.empty()?(d.l+d.h)/2:max(d.l,min(d.h,seed[j]-seed[i])));I zz=convex?I(ref[j])-I(ref[i]):I(z);I p=rc[i]*rc[j],c=bc[i]*bc[j],v=epair(p,c,cospi(zz),w[i]*w[j]);I grad=-PI*p*sinpi(zz)*v/I(2);I cos=cospi(d);I H=epair(p,c,cos,w[i]*w[j])*sq(PI)*(sq(p)*(I(1)-sq(cos))/I(4)-p*cos/I(2));
     long long g=llround((grad.l+grad.h)/2*100000000);I g0=I(double(g))/I(100000000);I dz=d-zz;C.v=C.v+v-g0*zz+(grad-g0)*dz+(convex?I(0):I(min(0.,H.l))*sq(dz)/I(2));co[i]-=g;co[j]+=g;
    }
    double l=transaff(co,AD,n,C,dx);LB=max(LB,l);if(LB>T.h)return 4;
   }
  }
 }
 // One tangent at midpoint and tangents at reference configurations.
 vector<vector<double>> seeds=o.seeds;seeds.push_back({});
 for(auto &seed:seeds){I C=base;array<long long,5> co{};auto ref=projectseed(n,D,seed);bool convex=angularPD(n,b,r,w,D,ref);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   I d(-D[j][i],D[i][j]);double z=convex?ref[j]-ref[i]:(seed.empty()?(d.l+d.h)/2:max(d.l,min(d.h,seed[j]-seed[i])));
   I zz=convex?I(ref[j])-I(ref[i]):I(z);I p=r[i]*r[j],c=b[i]*b[j],v=epair(p,c,cospi(zz),w[i]*w[j]);
   I grad=-PI*p*sinpi(zz)*v/I(2);I cos=cospi(d);I Hess=epair(p,c,cos,w[i]*w[j])*sq(PI)*(sq(p)*(I(1)-sq(cos))/I(4)-p*cos/I(2));
   // g0 is exact integer / 1e8. Account for all slope/curvature error over d-z.
   long long g=llround((grad.l+grad.h)/2*100000000);I g0=I(double(g))/I(100000000);I dz=d-zz;
   C=C+v-g0*zz+(grad-g0)*dz+(convex?I(0):I(min(0.,Hess.l))*sq(dz)/I(2));
   co[i]-=g;co[j]+=g;
  }
  double l=dn(C.l+transport(co,D,n));LB=max(LB,l);if(LB>T.h)return 4;
 }
 return 0;
}
int main(int argc,char**argv){
 int kind=argc>1?stoi(argv[1]):3;long long lim=argc>2?stoll(argv[2]):1000000;string name=argc>3?argv[3]:"mirror"+to_string(kind)+"_28";vector<Order> orders;
 if(kind==3)orders.push_back({"FPPP",4,3,{{0,.4118774088912568,1.,1.5881225911087258}}});
 else {
  // Two cyclic orders up to choosing the first fixed point, reversal, and relabeling pairs:
  // adjacent P's -> FFFPP; separated P's -> FFPFP (cyclic equivalent FPFFP).
  orders.push_back({"FFFPP",5,2,{}});orders.push_back({"FPFFP",5,2,{{0,.4017031749218654,.7945472655697413,1.2232887665372845,1.6116443832686422},{0,.4596098231691037,.8679452049320664,1.2966867058996099,1.6483433529498019},{0,.45586751,.86397673,1.29271823,1.64635911}}});
 }
 double bl=rt((I(1)-Q)/I(2)).l,bh=.95; // b>=.95 impossible with any other paired orbit; check below.
 if((I(bh)*I(bl)-rt(I(1)-sq(I(bh)))*rt(I(1)-sq(I(bl)))).l<=Q.h)throw runtime_error("normal upper not justified");
 if(kind==3)bh=.84; // frame bound at b=.84 and other two min normals
 if(kind==3){I fn=I(2)*(sq(I(bh))+I(2)*sq(I(bl)));I L=I(39.52629104425877)+rat(9,8)*rat(2167177,12773376)*sq(fn-rat(7,3));if(L.l<=T.h)throw runtime_error("frame upper not justified");}
 vector<pair<int,MB>> stack;for(int j=0;j<(int)orders.size();j++)stack.push_back({j,{{I(bl,bh),I(bl,bh),I(bl,bh)},0}});
 if(argc>4){stack.clear();ifstream f(argv[4]);int j;MB b;while(f>>j>>b.dep>>b.b[0].l>>b.b[0].h>>b.b[1].l>>b.b[1].h>>b.b[2].l>>b.b[2].h)stack.push_back({j,b});}
 long long cnt[5]={0};vector<pair<int,MB>> pending;int maxd=0;double margin=INF;long long visited=0;
 while(!stack.empty()&&visited<lim){auto [j,b]=stack.back();stack.pop_back();visited++;double lb=0;int z=mt(orders[j],b,lb);cnt[z]++;maxd=max(maxd,b.dep);if(z){if(z>=3)margin=min(margin,dn(lb-T.h));continue;}
  int v=0;for(int i=1;i<kind;i++)if(b.b[i].h-b.b[i].l>b.b[v].h-b.b[v].l)v=i;double m=(b.b[v].l+b.b[v].h)/2;
  if(b.dep>=66||m<=b.b[v].l||m>=b.b[v].h){pending.push_back({j,b});continue;}MB c=b;b.b[v].h=m;c.b[v].l=m;b.dep++;c.dep++;stack.push_back({j,c});stack.push_back({j,b});
 }
 stack.insert(stack.end(),pending.begin(),pending.end());ofstream f(name+"_frontier.txt");f<<setprecision(17);for(auto [j,b]:stack)f<<j<<" "<<b.dep<<" "<<b.b[0].l<<" "<<b.b[0].h<<" "<<b.b[1].l<<" "<<b.b[1].h<<" "<<b.b[2].l<<" "<<b.b[2].h<<"\n";
 cout<<setprecision(17)<<"kind "<<kind<<" visited "<<visited<<" split "<<cnt[0]<<" moments "<<cnt[1]<<" cap "<<cnt[2]<<" direct "<<cnt[3]<<" tangent "<<cnt[4]<<" frontier "<<stack.size()<<" depth "<<maxd<<" minMargin "<<margin<<"\n";
}
