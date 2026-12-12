// Integer interval certificate. Compile with g++ -std=c++17 -O3.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <array>
using namespace std;
using L=long long;
using W=__int128;
constexpr int p=36;
constexpr L S=L(1)<<p;
static_assert((-W(1)>>p)==-1);
L floorp(W a){W x=a>>p; assert(x>-S*8192&&x<S*8192);return x;}
L root(L x){
    assert(x>=0);
    L r=llround(sqrt((double)x*S));
    assert(r>=0&&r<4*S);
    if(W(r)*r>W(x)*S)--r;
    assert(r>=0&&W(r)*r<=W(x)*S&&W(r+1)*(r+1)>W(x)*S);
    return r;
}
struct I {
    L l,h;
    I(int a=0): l(S*a),h(S*a) {}
    I(L a,L b):l(a),h(b){assert(-8192*S<a&&a<=b&&b<8192*S);}
    I pos()const{return I(max(0LL,l),max(0LL,h));}
    I sq()const{
        L x=max({0LL,l,-h}),y=max(h,-l);
        return I(floorp(W(x)*x),-floorp(-W(y)*y));
    }
};
I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
I operator-(I a){return {-a.h,-a.l};}
I operator*(I a,int b){return b>=0?I(a.l*b,a.h*b):I(a.h*b,a.l*b);}
I operator*(int b,I a){return a*b;}
I operator*(I a,I b){
    W u=W(a.l)*b.l,v=W(a.h)*b.l,w=W(a.l)*b.h,z=W(a.h)*b.h;
    return {floorp(min({u,v,w,z})),-floorp(-max({u,v,w,z}))};
}
I operator/(I a,I b){
    assert(b.l>S/100);
    return a*I(W(S)*S/b.h,(W(S)*S+b.l-1)/b.l);
}
I span(int a,int b){return I(a*S/1000,(b*S+999)/1000);}
using Box=array<I,6>;
using Pair=array<I,4>;
int counts[40]={},angular=0,ordinary=0;
bool broad;
bool check(Box box){
    auto [a,b,m,H,R,Lam]=box;
    // R > (a*Lam+b)/(m+a*Lam+b) follows from F_xy > 0.
    L cap=(broad?420:300)*S/1000;
    I vlo=a*Lam+b; I low=I(vlo.l,vlo.l)/(I(m.h,m.h)+I(vlo.l,vlo.l));L cut=max(R.l,low.l); if(cut>R.h)return true;R=I(cut,R.h);
    I K=1-R,A=2*Lam*K,k=K*H,d=R*H,h=A*H;
    I X=b+d,Y=b-d,xy=2*m*R-a*A-2*b*K;
    if(xy.h<=0 || X.l>cap ||
       Y.h < -a.h || (m+k).l>(broad?843:807)*S/1000 || h.l>(broad?160:260)*S/1000 || max(k.l,d.l)>(broad?120:200)*S/1000)return true;
    I r=1-a.sq()-h.sq(),u=1-X.sq()-(m-k).sq(),v=1-Y.sq()-(m+k).sq();
    for(I* z:{&r,&u,&v}){
        L min2=(broad?(z==&r?240:290):350)*S/1000;
        if(z->h<min2)return true;
        *z=I(root(max(z->l,min2)),root(z->h)+1);
    }
    I V=u*v,Z=b.sq()-d.sq()-m.sq()+k.sq()+V,D=Z-2*V;
    if(max({Z.l,(-a*X+h*(m-k)+r*u).l,(-a*Y-h*(m+k)+r*v).l})>cap)return true;
    I ell=(u+v)/2,C=2*(m*K-b*R),delta=C/(2*ell),pc=m*A-a*R+r*delta,nc=m*A-a*R-r*delta;
    I yp=1-u.sq()-v.sq(),pp=-a*b-h*k+r*ell,np=-a*b-h*k-r*ell;
    if(max({(pp+H*pc).l,(pp-H*pc).l,(yp+2*H*C).l,(yp-2*H*C).l})>cap)return true;
    Z=1-2*(d.sq()+m.sq()+(H*delta).sq());D=-1+2*(b.sq()+k.sq()+(H*delta).sq());
    I Fyy=2*h.sq()+4*(m.sq()+k.sq()),Fxx=1+2*a.sq()+4*(b.sq()+d.sq()),Fzz=7-Fxx-Fyy,Fxy=2*xy.pos();

    // Angular derivative of p_0.
    if(pc.h<=0 && (m*A-a*R).h<=0 && (a-2*Lam*(b+I(1)/4)).l>0 && (a-a*b-h*k+H*(m*A-a*R)).l>=0){++angular;return true;}
    // Vary (a,b,m) alone, keeping (h,k,d) fixed.
    auto pure=[&](){
        I t[]={-a,X,Y,1-2*r.sq(),1-2*v.sq(),1-2*u.sq(),Z,D,pp+H*pc,pp-H*pc,np+H*nc,np-H*nc};
        I G[12][3],s1[3];
        for(int j=0;j<3;j++){
           int da=j==0,db=j==1,dm=j==2;
           s1[j]=2*(Fxx-Fzz)*(a*da+2*b*db)+4*(Fyy-Fzz)*m*dm+H*Fxy*(4*(d*dm-k*db)-2*h*da);
           I dr=-a*da/r,du=-(X*db+(m-k)*dm)/u,dv=-(Y*db+(m+k)*dm)/v;
           I gx=-da*X-a*db+h*dm,gy=-da*Y-a*db-h*dm;
           I gu=dr*u+r*du,gv=dr*v+r*dv;
           I dz=4*H*delta*(dv-du),dz1=-8*m*dm+dz,dd1=8*b*db-dz;
           I z[]={-2*da,2*db,2*db,4*a*da,
                4*(Y*db+(m+k)*dm),4*(X*db+(m-k)*dm),dz1,dd1,
                2*(gx+gu),2*(gy+gv),2*(gx-gu),2*(gy-gv)};
           for(int i=0;i<12;i++)G[i][j]=z[i];
        }
        static constexpr int opts[][3]={
            {1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,-1},{0,0,1},
            {2,1,0},{-2,-1,0},{2,1,1},{2,1,-1},{-2,-1,1},{-2,-1,-1},
            {1,-1,0},{-1,1,0},{0,-1,1},{0,1,-1},{1,0,1},{-1,0,-1},{-1,0,1},{1,0,-1},
            {0,-2,1},{0,2,-1},{0,-3,1},{0,3,-1},{0,-4,1},{0,4,-1},
            {1,-2,1},{-1,2,-1},{1,-3,1},{-1,3,-1},{1,-4,1},{-1,4,-1},
            {1,1,0},{-1,-1,0},{2,0,1},{-2,0,-1},{2,0,-1},{-2,0,1}
        };
        for(auto &o:opts){
            auto val=[&](I* y){return o[0]*y[0]+o[1]*y[1]+o[2]*y[2];};
            I c0=(1-2*a+4*b)*(4*o[1]-2*o[0]);
            if(c0.l<0)continue;
            I c1=val(s1);if((c0+c1).l<=0)continue;
            L g[12],th[12],tl[12];
            for(int j=0;j<12;j++){
                 g[j]=val(G[j]).l;
                 th[j]=g[j]>=0?t[j].l:t[j].h;
                 tl[j]=g[j]>=0?t[j].h:t[j].l;
            }
            // Piecewise linear minorants on the two sides of split.
            auto hh=[&](L w){
                W p=0;for(int j=0;j<12;j++)p+=W(g[j])*max(0LL,th[j]-w);
                return p>=0;
            };
            auto ll=[&](L w){
                W p=W(c1.l)*S-W(w)*(w>=0?c0.h:c0.l);
                for(int j=0;j<12;j++)p+=W(g[j])*max(0LL,w-tl[j]);
                return p>=0;
            };
            L split=-S/10;
            bool ok=hh(split)&&ll(split);
            for(int j=0;j<12&&ok;j++)if(g[j]>0){
                if(th[j]>=split && !hh(th[j]))ok=false;
                if(tl[j]<=split && !ll(tl[j]))ok=false;
            }
            if(ok){++ordinary;return true;}
        }
        return false;
    };
    // e=d', x=k', z=h', B=-b'/H, M=-m*m'/H.  t selects a variation.
    auto test=[&](int e,I x,int t,int sp,int sy){
        I z,B,W1,r1,M,U,B1,B0;
        if(t<0){ // preserve the diagonal entries of F
            z=I(-t)/10;
            B=e*R/(a+b);
            M=K*x+A*z/2;
            U=2*(B*b+A*z/2-R*e);
            W1=4*(A*z-2*a*B);
            r1=-W1/(4*r);
            B0=8*K*(1-Lam)*(2*x-z);
            B1=Fxy*(4*(e*m-b*x-d*M*H/m+B*H*(h+k))-2*a*z);
            if(W1.l<0||(4*(e*m-b*x-d*M*H/m+B*H*(h+k))-2*a*z).l<=0)return false;
        }else{
            if(t==0){ // preserve both same-side products P+, P-
                I A0=a*ell+r*b,A1=a*delta+r*R,D0=r*m-h*H*delta,D1=-(r*K+A*ell);
                I den=D0.sq()-H.sq()*D1.sq();
                if(den.l<=S/100)return false;
                x=(A0*D0-H.sq()*A1*D1)/den;
                M=m*(A1*D0-A0*D1)/den;
                U=2*(M-K*x-R);
                if(x.l<0)return false;
            }else{
                M=(R*e+K*x)*t;
                U=2*(t-1)*(R*e+K*x);
            }
            B1=4*(R*e*(Fxx-Fzz)+(K*x-M)*(Fyy-Fzz)+Fxy*(e*m-b*x-d*M*H/m));
            B0=16*K*(1-Lam)*x;
            if((B1-D*B0).l<=0)return false;
        }
        I J=2*(m*x-b*e-M*H*k/m+d*B*H),JH=m*z-h*M*H/m+2*B*H*d-e*a;
        I ell1=(U*ell-J*delta)/(2*V),delta1=(J*ell-U*H.sq()*delta)/(2*V);
        I v1=(U*(ell.sq()+H.sq()*delta.sq())-J*sy*(sy*C).pos())/V;
        I Z1=U+4*(K*x-b*B)+v1,D1=U+4*(K*x-b*B)-v1;
        I cs=sy*(sy*C).pos();
        I adj=cs*(J-U*H.sq()*cs/(2*ell.sq()))/V;
        D1.l=max(D1.l,(4*(K*x-b*B)+adj).l);
        Z1.l=max(Z1.l,(2*U+4*(K*x-b*B)-adj).l);
        I p1=(a+2*b)*B-K*z-A*x;
        // (mean, signed half-difference/H, derivative of mean/H, derivative of half-difference).
        Pair P{pp,(sp*pc).pos(),p1+r1*ell+r*ell1,sp*(JH+r1*H.sq()*delta+r*delta1)};
        Pair N{np,-nc,p1-r1*ell-r*ell1,-JH+r1*H.sq()*delta+r*delta1};
        Pair Y0{yp,(sy*2*C).pos(),-2*U,sy*2*J};
        Pair X0{b,R,-B,I(e)};
        if(t==0){P[2]=P[3]=0; N[2]=-2*A*x; N[3]=2*(a+h*H*M/m);}
        if(D1.l<0)return false;
        auto endpoints=[&](Pair t){auto [p,c,i,j]=t;return Pair{p+H*c,p-H*c,H*i+j,H*i-j};};
        auto [Pp,Pm,pa,pb]=endpoints(P);
        auto [Np,Nm,na,nb]=endpoints(N);
        auto [Yh,Yl,ya,yb]=endpoints(Y0);
        if(min({pa.l,na.l,ya.l})<0 || max({pb.h,nb.h,yb.h})>0)return false;
        if(max(Np.h,Nm.h)>=min({Z.l,Pp.l,Yh.l,X.l}))return false;
        if(D.h>=min({Np.l,Nm.l,Z.l,Pm.l,Yl.l,Y.l}))return false;
        auto lower=[&](Pair t,I w){
            auto [p,c,i,j]=t;
            I val=2*(i*(p-w)+j*c);
            if((p-H*c).l>=w.h)return val.l;
            if((p+H*c).h<=w.l)return 0LL;
            if(H.h>0 && (p+H*c-w).l>0){
                W quotient=W((p+H*c-w).l)*max(0LL,(H*i+j).l)/H.h;
                assert(0<=quotient && quotient<W(8192)*S);
                L partial=(L)quotient;
                if((p-H*c).h<=w.l)return partial;
                return min(val.l,partial);
            }
            return min({i.l,j.l,c.l})>=0?0LL:min(0LL,val.l);
        };
        if((B*H).h>e*S)return false;
        I w0=1-2*r.sq();
        if(t<0 && (D.h>=-a.h || -a.l>=min(Np.l,Nm.l) || w0.l<=max(Np.h,Nm.h)))return false;
        auto at=[&](I w,int skip=0){
            return (2*Z1*(Z-w).pos()+W1*(w0-w).pos()).l+
                (skip==1?0:2*lower(X0,w))+(skip==2?0:2*lower(P,w))+(skip==3?0:lower(Y0,w));
        };
        // At N_+, try both complementary and direct formulas.
        if((Np.h>min({Y.l,Yl.l,Pm.l})||(B1-Np*B0+2*D1*(Np-D).pos()+4*B*(Np+a).pos()+4*nb*N[1].pos()).l<0) && at(Np)+4*(nb*(-N[1]).pos()).l<0)return false;
        if(t<0&&(at(w0)<0))return false;
        if(at(Yh,3)<0||at(Pp,2)<0||at(Z)<0||at(X,1)<0)return false;
        counts[20+t]++;
        return true;
    };
    // Verify all signs still possible in the current box.
    for(int sp:{-1,1})for(int sy:{-1,1}){
        if((sp*pc).h<0||(sy*C).h<0)continue;
        auto T=[&](int e,int x,int t){return test(e,x,t,sp,sy);};
        bool ok=sy<0 ? T(1,0,1)||T(1,0,2) : sp>0 ?
            T(1,2,1)||T(1,0,0)||T(1,1,-11)||T(1,1,-12)||T(1,2,2)||T(1,2,3) :
            T(2,1,1)||T(1,0,0)||T(2,1,2)||T(3,1,1)||T(3,1,2);
        if(!ok)return pure();
    }
    return true;
}
L nodes=0;
void run(Box b){
    ++nodes;
    if(check(b))return;
    L w=0;int k=0;
    for(int i=0;i<6;i++){
        L t=(b[i].h-b[i].l)*(i==5?1:i==4?2:i==3?5:8);
        if(t>w){w=t;k=i;}
    }
    if(w<200||nodes>6000000){
        printf("OPEN %lld\n",nodes);
        for(auto x:b)printf("%.10f %.10f\n",x.l/double(S),x.h/double(S));
        exit(1);
    }
    auto old=b[k];
    L mid=(old.l+old.h)/2;
    b[k].l=mid;run(b);
    b[k]={old.l,mid};run(b);
}
int main(){
    for(bool big : {false,true}){
        broad=big;nodes=angular=ordinary=0;
        for(auto &c:counts)c=0;
        if(big)run({span(700,870),span(70,300),span(620,800),span(0,240),span(0,1000),span(0,1000)});
        else run({span(620,807),span(0,300),span(550,807),span(0,400),span(0,1000),span(0,1000)});
        printf("Domain %d PASS nodes %lld angular %d ordinary %d\n",big+1,nodes,angular,ordinary);
        for(int i=0;i<40;i++)if(counts[i])printf("t=%d %d\n",i-20,counts[i]);
        fflush(stdout);
    }
}
