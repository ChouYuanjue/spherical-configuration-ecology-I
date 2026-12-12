"""exact interval verification of second response, shell splitting and angular signs.
Uses the jet chart and exact directed interval arithmetic; no search.
"""
from series import J, setup, evaljet, solve, I, F
from interval112 import exp, inf, sup
from math import factorial
from pathlib import Path
import json
X,B=setup('mirror'); m=len(B)-1
J.n=1
H=list(map(list,zip(*[[g[1] for g in evaljet(X,B,[J([0,int(k==j+1)]) for k in range(m+1)],'inv')] for j in range(m)])))
J.n=2
G=evaljet(X,B,[J([0,1])]+[J(0)]*m,'inv')
W,piv=solve(H,[-g[2] for g in G]);p=W[2]
assert inf(p)>F(-173077,100000) and sup(p)<F(-173076,100000)
assert inf(p-I(F(-45,26)))<=0<=sup(p-I(F(-45,26))) # consistency check, not proof of exact equality
r5=I(5).sqrt();u=(r5-1)/4;v=-(r5+1)/4
s=((5+r5)/8).sqrt();s2=((5-r5)/8).sqrt()
b1=2*(1-u*v)+4*p*s2*s
b2=2*(1-v*u)-4*p*s*s2
assert sup(b1)<-1 and inf(b2)>1
D2=4-r5*(exp(2*u)-exp(2*v)); assert inf(D2)>0
kappa=5*b1**5/(16*factorial(5)); omega=5*b1**10/(512*factorial(10))
assert sup(kappa)<0 and inf(omega)>0
# the intervals for tenth anisotropy and quartic
old=json.loads(Path(__file__).with_name('series.json').read_text())[0]
def restore(z): return I(F(z[0]),F(z[1]))
Delta=restore(old['difference']); quartic=restore(old['mirror']['E'][4]); assert inf(Delta)>45966 and sup(Delta)<45967 and inf(quartic)>55
cstar=-Delta/(2*kappa)
out={'W2': [w.bound() for w in W], 'p':p.bound(),'stable_pivots':piv,'b1':b1.bound(),'b2':b2.bound(),'D_exp2':D2.bound(),'kappa_cos10':kappa.bound(),'omega_cos20':omega.bound(),'quartic':quartic.bound(),'delta10':Delta.bound(),'cstar':cstar.bound()}
for name,z in [('p',p),('b1',b1),('b2',b2),('D_exp2',D2),('kappa',kappa),('omega',omega),('cstar',cstar)]: print(name,z.midpoint(),z.bound())
Path(__file__).with_name('splitting.json').write_text(json.dumps(out,indent=2))
