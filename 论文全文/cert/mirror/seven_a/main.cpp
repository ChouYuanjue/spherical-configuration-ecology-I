// Seven points with one fixed point under reflection. Groups I and II.
#include <bits/stdc++.h>
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
using namespace std; using I=long long; using W=long long;
const I S=1LL<<25;
I dn(W a,W b){assert(b>0);W q=a>=0?a/b:-((-a+b-1)/b);return (I)q;} I up(W a,W b){return -dn(-a,b);}
I ml(I a,I b){return dn((W)a*b,S);} I mh(I a,I b){return up((W)a*b,S);}
struct R{I l,h; R(I a=0):l(a),h(a){assert(abs(a)<=64*S);} R(I a,I b):l(a),h(b){assert(-64*S<=a&&a<=b&&b<=64*S);}};
R operator+(R a,R b){return {a.l+b.l,a.h+b.h};} R operator-(R a,R b){return {a.l-b.h,a.h-b.l};} R operator-(R a){return {-a.h,-a.l};}
R operator*(R a,R b){W p[]={(W)a.l*b.l,(W)a.l*b.h,(W)a.h*b.l,(W)a.h*b.h};return {dn(*min_element(p,p+4),S),up(*max_element(p,p+4),S)};}
R rat(I a,I b=1){return {dn((W)a*S,b),up((W)a*S,b)};} R times(R a,I k){return k>=0?R(a.l*k,a.h*k):R(a.h*k,a.l*k);} R divi(R a,I k){assert(k>0);return {dn(a.l,k),up(a.h,k)};}
R inv(R a){assert(a.l>0);return {dn((W)S*S,a.h),up((W)S*S,a.l)};} R operator/(R a,R b){return a*inv(b);}
R square(R a){I mn=max({0LL,a.l,-a.h}),mx=max(abs(a.l),abs(a.h));return {ml(mn,mn),mh(mx,mx)};}

// Branches I and II of the seven-point reflection problem.  Endpoints are multiples of 2^-25.
R pos(R x){ return {max(0LL,x.l),max(0LL,x.h)}; }
I root(I x){
    assert(x>=0);
    W y=(W)x*S;
    I t=(I)sqrtl((long double)y);
    while((W)t*t>y)--t;
    while((W)(t+1)*(t+1)<=y)++t;
    return t;
}
using Box=array<R,6>;
const R one(S),two(2*S);
bool large,upperL;
R Q,wide,zmin,rmin,hcap,kcap;
struct Pair{ R p,c,i,j; };
struct End{ R x,y,dx,dy; };

// Nonpositive mixed moment. Optional compact preorder proof stream.
// 0: split by the fixed longest weighted axis; 1..6: elementary exclusions;
// 7..9: principal directions; A..F: shape-coordinate directions; G: one-pair test.
ifstream proofIn;
ofstream proofOut;
const string symbols = "0123456789ABCDEFG";
I calls,tries;
int test(Box box,int wanted) {
    ++calls;
    auto attempt=[&](int id){
        if(wanted>=0 && wanted!=id)return false;
        ++tries;return true;
    };
    auto [a,b,m,H,rho,L]=box;
    R B=one-L,h=L*H,k=B*H,d=rho,G=rho;
    auto restrictHI=[](R &x,I y){if(y<x.l)return false;x.h=min(y,x.h);return true;};
    R hh=one-rmin-square(a),kk=one-zmin-square(b-d*H);
    if(min(hh.h,kk.h)<0)return 3;
    if(!restrictHI(h,min(hcap.h,root(hh.h)+1))||!restrictHI(k,min(kcap.h,root(kk.h)+1-m.l)))return 2;
    if(B.l>0&&!restrictHI(H,up(k.h*S,B.l)))return 2;
    if(L.l>0&&!restrictHI(H,up(h.h*S,L.l)))return 2;
    if(rho.l>0&&!restrictHI(H,up(min(kcap.h,Q.h-b.l)*S,rho.l)))return 2;
    h.h=min(h.h,(L*H).h);k.h=min(k.h,(B*H).h);
    if(!restrictHI(a,root(max(0LL,(one-rmin-square(h)).h))+1))return 2;
    if(!restrictHI(m,root(kk.h)+1-k.l))return 2;
    // The first two upper bounds on m*G agree algebraically.
    // Here L=h/H and G=d/H.
    I hi=min({rho.h,((a*L+times(b*B,2))/times(m,2)).h,
      ((times(b,2)+(a-times(b,2))*L)/times(m,2)).h,
      ((a+b)/times(m,3)).h,((a+b)*B/m).h});
    if(H.l>0)hi=min(hi,up((W)min(kcap.h,Q.h-b.l)*S,H.l));
    if(hi<rho.l)return 1;
    G=R(rho.l,hi);d=G*H;
    if(h.l>hcap.h||k.l>kcap.h||d.l>kcap.h)return 2;
    h.h=min(h.h,hcap.h);k.h=min(k.h,kcap.h);d.h=min(d.h,kcap.h);
    R X=b+d,Y=b-d;
    if(X.l>Q.h || Y.h < -a.h || (m+k).l>wide.h)return 2;
    R r2=one-square(a)-square(h),u2=one-square(X)-square(m-k),v2=one-square(Y)-square(m+k);
    if(r2.h<rmin.l || min(u2.h,v2.h)<zmin.l)return 3;
    auto sqr=[](R x){return R(root(max(zmin.l,x.l)),root(x.h)+1);};
    R r(root(max(rmin.l,r2.l)),root(r2.h)+1),u=sqr(u2),v=sqr(v2),V=u*v;
    R Z=square(b)-square(d)-square(m)+square(k)+V;
    if(Z.l>Q.h || (-a*X+h*(m-k)+r*u).l>Q.h || (-a*Y-h*(m+k)+r*v).l>Q.h)return 4;
    R W0=one-times(r2,2),ell=divi(u+v,2);
    R C=times(m*B-b*G,2);
    C.l=max(C.l,(times(B*(m-b*(a+b)/m),2)).l);
    if(C.l>C.h)return 3;
    R Dlt=C/times(ell,2),c=m*L-a*G;
    R ell2=one-square(b)-square(d)-square(m)-square(k)-square(H*Dlt);
    if(ell2.h<=0)return 6;
    if(max(root(max(0LL,ell2.l)),ell.l)>min(root(ell2.h)+1,ell.h))return 6;
    ell=R(max(root(max(0LL,ell2.l)),ell.l),min(root(ell2.h)+1,ell.h)); Dlt=C/times(ell,2);
    R Valt=square(ell)-square(H*Dlt);
    if(max(Valt.l,V.l)>min(Valt.h,V.h))return 6;
    V=R(max(Valt.l,V.l),min(Valt.h,V.h));
    // Torque at the pair with projection p_0.
    if((L*b-a*B).l>=0 && (c+r*Dlt).l>=0 && (c-r*Dlt).l>=0)return 5;
    
    R p=-a*b-h*k;
    Pair P{p+r*ell,c+r*Dlt},N{p-r*ell,c-r*Dlt};
    R ratio=r/ell, cp=m-G*(a+b*ratio)+m*B*(ratio-one), cn=m-G*(a-b*ratio)-m*B*(one+ratio);
    if(max(cp.l,P.c.l)>min(cp.h,P.c.h)||max(cn.l,N.c.l)>min(cn.h,N.c.h))return 6;
    P.c=R(max(cp.l,P.c.l),min(cp.h,P.c.h));
    N.c=R(max(cn.l,N.c.l),min(cn.h,N.c.h));
    Pair Y0{two*(square(b)+square(d)+square(m)+square(k))-one,times(C,2)},X0{b,G};
    auto endpoints=[&](Pair t){return End{t.p+H*t.c,t.p-H*t.c,H*t.i+t.j,H*t.i-t.j};};
    End A=endpoints(P),E=endpoints(N),F=endpoints(Y0);
    bool clash=false;auto intersect=[&](R& a,R b){if(max(a.l,b.l)>min(a.h,b.h)){clash=true;return;}a=R(max(a.l,b.l),min(a.h,b.h));};
    auto tighter=[&]{
      intersect(A.x,-a*X+h*(m-k)+r*u);
      intersect(A.y,-a*Y-h*(m+k)+r*v);
      intersect(E.x,-a*X+h*(m-k)-r*u);
      intersect(E.y,-a*Y-h*(m+k)-r*v);
      intersect(F.x,one-two*v2);
      intersect(F.y,one-two*u2);
    };
    tighter();
    if(clash||max({A.x.l,F.x.l,A.y.l,F.y.l})>Q.h)return 6;
    R D=-one+two*(square(b)+square(k)+square(H*Dlt));
    intersect(D,Z-two*V);if(clash)return 6;
    {
        R zc=one-two*(square(d)+square(m)+square(H*Dlt));
        intersect(Z,zc);if(clash)return 6;
        // Move the positive-side projection downwards, holding its abscissa fixed.
        R xy=times(-a*h-times(b*k,2)+times(m*d,2),2); if(xy.l>0)return 6; xy.h=min(xy.h,0LL);
        if(attempt(16) && !upperL && C.l>=0 && (m-k).l>=0 && (r*(m-k)-u*h).l>=0
           && min(A.x.l,Z.l)>=max(E.x.h,F.y.h)){
            R s0=times(two*k-h,4); // S dot (0,-2,0) = 4(2k-h)
            R lhs=two*square(h)+times(square(m)+square(k),4);
            R rhs=rat(6)-times(square(a),2)-times(square(b)+square(d),4)-lhs;
            R s1=two*((rhs-lhs)*(m-k)-xy*X);
            R ex=-(h+r*(m-k)/u);
            R low=s1-D*s0+two*ex*pos(D-E.x)-times((m-k)*pos(D-F.y),4);
            if(low.l>0)return 16;
        }
    }
    // (da,db,dm) variations. The three odd coordinates stay fixed.
    auto improve=[&](I bb,I mm,I aa=0){
        R da=rat(aa),db=rat(bb),dm=rat(mm);
        R s0=(one-times(a,2)+times(b,4))*(times(db,4)-times(da,2));
        if(s0.l<0)return false;
        R tx=one+times(square(a),2)+times(square(b)+square(d),4);
        R ty=times(square(h),2)+times(square(m)+square(k),4);
        R tz=rat(7)-tx-ty;
        R xy=times(-a*h-times(b*k,2)+times(m*d,2),2);
        R s1=times((tx-tz)*(a*da+times(b*db,2)),2)+times((ty-tz)*m*dm,4)
              +times(xy*(-da*h-times(db*k,2)+times(dm*d,2)),2);
        if((s0+s1).l<=0)return false;
        R dr=-a*da/r,du=-(X*db+(m-k)*dm)/u,dv=-(Y*db+(m+k)*dm)/v;
        R vz=times(b*db-m*dm,2),vv=du*v+u*dv;
        R gx=-da*X-a*db+h*dm,gy=-da*Y-a*db-h*dm;
        R gu=dr*u+r*du,gv=dr*v+r*dv;
        R t[]={-a,X,Y,W0,F.x,F.y,Z,D,A.x,A.y,E.x,E.y};
        R z[]={-times(da,2),times(db,2),times(db,2),times(a*da,4),
                times(Y*db+(m+k)*dm,4),times(X*db+(m-k)*dm,4),times(vz+vv,2),times(vz-vv,2),
                times(gx+gu,2),times(gy+gv,2),times(gx-gu,2),times(gy-gv,2)};
        for(int j=0;j<12;j++)if(z[j].h>0){
            I high=0,low=(s1-t[j]*s0).l;
            for(int w=0;w<12;w++)if(w!=j){
               high+=(z[w]*pos(t[w]-t[j])).l;
               low+=(z[w]*pos(t[j]-t[w])).l;
            }
            if(high<0 && low<0)return false;
        }
        return true;
    };

    // H>0 and d>=0; B=1-L, G=d/H.
    auto principal=[&](int n){
        R eta=rat(n,2),e=eta*(a+b)/times(m,2),beta=eta*G/times(m,2);
        R U=L-a*beta*two, r1=-U/r;
        R J=m-times(b*e,2)-H*k/m+times(d*beta*H,2);
        R JH=m-h*H/times(m,2)+times(beta*H*d,2)-e*a;
        R ell1=(U*ell-J*Dlt)/times(V,2),Dlt1=(J*ell-U*square(H)*Dlt)/times(V,2);
        R adj=C*(J-U*square(H)*C/times(square(ell),2))/V;
        R D1=times(B,2)-times(b*beta,4)+adj;
        R W1=times(U,4),Z1=times(U+B,2)-times(b*beta,4)-adj;
        R B1=times((one-eta)*pos(a*L+times(b*B-m*G,2))*(a+b+d*H/m),4);
        if(D1.l<=0)return false;
        R i=-one+divi(L,2)+(a+times(b,2))*beta,di=r1*ell+r*ell1,dj=r1*square(H)*Dlt+r*Dlt1;
        P.i=i+di;P.j=JH+dj;
        N.i=i-di;N.j=JH-dj;
        Y0.i=times(U,-2);Y0.j=times(J,2);
        X0.i=-beta;X0.j=e;
        A=endpoints(P);E=endpoints(N);F=endpoints(Y0); tighter();
        if(min({A.dx.l,F.dx.l,P.c.l,Y0.c.l})<0 || max({A.dy.h,F.dy.h})>0)return false;
        
        if(D.h>=min({E.x.l,E.y.l,Z.l,A.y.l,F.y.l,W0.l}))return false;
        if(n && (D.h>=-a.h || -a.l>=min({E.x.l,E.y.l,Z.l,A.y.l,F.y.l,Y.l,W0.l}) || (e-H*beta).l<0))return false;
        R Nmax(max(E.x.l,E.y.l),max(E.x.h,E.y.h));
        if(Nmax.h>=min({A.x.l,F.x.l,W0.l,X.l}))return false;
        auto lower=[&](Pair t,R x){
            R val=times(t.i*(t.p-x)+t.j*t.c,2);
            if((t.p-H*t.c).l>=x.h)return val.l;
            R gap=t.p+H*t.c-x;
            if(gap.h<=0)return 0LL;
            R dx=H*t.i+t.j;
            I half=gap.l>0 && H.h>0 ? dn((W)gap.l*dx.l,H.h):0;
            if((t.p-H*t.c).h<=x.l)return half;
            return min(half,val.l);
        };
        auto base=[&](R x,int skip=0){
            return (skip==1?0:(W1*pos(W0-x)).l)+(skip==2?0:2*(Z1*pos(Z-x)).l)
               +(skip==3?0:2*lower(P,x))+(skip==4?0:lower(Y0,x))+(skip==5?0:2*lower(X0,x));
        };
        if(base(W0,1)<0||base(F.x,4)<0||base(A.x,3)<0||(n&&base(X,5)<0))return false;
        // Dual sum at N. The nonnegative contribution at -a can be dropped.
        auto atN=[&](R x,R c,R other){
            if(x.h<=min({A.y.l,F.y.l,Y.l})){
                R low=B1+times(D1*pos(x-D),2)+times(Z1*pos(x-Z),2)+times(pos(c)*other,4);
                if(low.l>=0)return true;
            }
            return base(x)+4*(other*pos(-c)).l>=0;
        };
        if(E.dx.h>0 && !atN(E.x,N.c,E.dy))return false;
        if(E.dy.h>0 && !atN(E.y,-N.c,E.dx))return false;
        I nlow=0;
        if(Nmax.h>=Z.l){
            if(N.c.l<0 || E.dx.l<0 || E.dy.h>0)return false;
            nlow=lower(N,Z);
        }
        if(base(Z,2)+2*nlow<0)return false;
        return true;
    };
    if(attempt(7)&&principal(0))return 7;
    if(attempt(8)&&principal(2))return 8;
    if(attempt(10)&&improve(0,-1))return 10;
    if(attempt(11)&&improve(1,0))return 11;
    if(attempt(12)&&improve(1,-1))return 12;
    if(attempt(13)&&improve(0,0,1))return 13;
    if(attempt(14)&&improve(1,0,2))return 14;
    if(attempt(15)&&improve(1,-1,2))return 15;
    if(attempt(9)&&principal(1))return 9;
    return 0;
}
bool run(){
    auto span=[](I a,I b){return R(rat(a,1000).l,rat(b,1000).h);};
    Q=rat(large?420:300,1000);
    wide=rat(large?843:807,1000);
    zmin=divi(one-Q,2);rmin=rat(large?240:350,1000);
    hcap=rat(large?16:26,100);kcap=rat(large?12:20,100);
    Box init=large ?
      Box{span(700,870),span(70,280),span(620,800),span(0,280),span(0,620),span(0,1000)}:
      Box{span(620,807),span(0,300),span(550,807),span(0,460),span(0,680),span(0,1000)};
    I n=0,cnt[17]={};
    calls=tries=0;
    cout<<(large?"B ":"A ")<<flush;
    // Split analytically at L=2/3. Outward rounding of both initial
    // boxes is only for enclosure. The sign is inherited by every child.
    for(bool top:{false,true}){
      upperL=top;
      init[5]=top?R(dn(2*S,3),S):R(0,up(2*S,3));
      vector<Box> stack{init};
      while(!stack.empty()){
        Box b=stack.back();stack.pop_back();++n;
        int wanted=-1;
        if(proofIn.is_open()){
            int c=proofIn.get();
            if(c==EOF || symbols.find(char(c))==string::npos)return false;
            wanted=(int)symbols.find(char(c));
        }
        int p=wanted==0?0:test(b,wanted);
        if(wanted>=0 && p!=wanted)return false;
        if(proofOut.is_open())proofOut.put(symbols.at(p));
        if(p>0){++cnt[p];continue;}
        int ax=0;I len=-1;
        for(int j=0;j<6;j++){
            const int weights[]={10,8,12,7,2,3};
            I t=(b[j].h-b[j].l)*weights[j];
            if(t>len)ax=j,len=t;
        }
        R x=b[ax];I a=dn(x.l+x.h,2);
        if(x.h-x.l<20 || n>32000000){
            cout<<" OPEN reason "<<p<<" nodes "<<n<<setprecision(12);
            for(R r:b)cout<<"  ["<<double(r.l)/S<<","<<double(r.h)/S<<"]";
            cout<<endl;return false;
        }
        b[ax]=R(x.l,a);stack.push_back(b);
        b[ax]=R(a,x.h);stack.push_back(b);
      }
    }
    assert(2*accumulate(cnt,cnt+17,0LL)==n+2);
    cout<<"PASS nodes "<<n<<" leaf counts";for(int j=1;j<=16;j++)cout<<' '<<cnt[j];cout<<endl;
    if(proofIn.is_open()||proofOut.is_open())cerr<<"checked boxes "<<calls<<" direction calls "<<tries<<endl;
    return true;
}
int main(int argc,char**argv){
    if(argc==3 && string(argv[1])=="--emit"){
        proofOut.open(argv[2],ios::binary); if(!proofOut)return 2;
    }else if(argc==3 && string(argv[1])=="--replay"){
        proofIn.open(argv[2],ios::binary); if(!proofIn)return 2;
    }else if(argc!=1)return 2;
    for(bool v:{false,true}){large=v;if(!run())return 1;}
    if(proofIn.is_open() && (proofIn.get()!=EOF || !proofIn.eof() || proofIn.bad()))return 1;
    if(proofOut.is_open()){proofOut.close(); if(!proofOut)return 2;}
    return 0;
}
