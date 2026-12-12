"""M869. Recompute the rational row sums without adjoining sqrt(D)."""
from fractions import Fraction as Q
from pathlib import Path
import json

def means(total,product):
    # Both nodes satisfy t^2=total*t-product. a=mean P_n, b=mean tP_n.
    a0,b0=Q(1),total/2
    a,b=b0,total*b0-product
    yield a0
    yield a
    for n in range(1,255):
        c=((2*n+1)*b-n*a0)/(n+1)
        d=((2*n+1)*(total*b-product*a)-n*b0)/(n+1)
        a0,b0,a,b=a,b,c,d
        yield a

def single(t):
    return means(2*t,t*t)

def main():
    m,D=Q(-37,200),Q(9223,120000)
    columns=(single(Q(-81,100)),single(Q(-18,25)),single(Q(3,10)),means(2*m,m*m-D))
    values=[8*(1+a+b+3*q+2*r) for a,b,q,r in zip(*columns)]
    bound=Q(15667,10000)
    if len(values)!=256 or values[:4]!=[64,0,0,bound]:
        raise ValueError('Unexpected low-degree terms')
    for n in range(3,256):
        if values[n]<bound: raise ValueError(f'Bound failed at degree {n}')
    saved=Path(__file__).resolve().parent.parent/'论文全文'/'cert'/'extra'/'twopoint40.json'
    data=json.loads(saved.read_text(encoding='utf-8-sig'))
    if values!=[Q(v) for v in data['all_checked_values']]:
        raise ValueError('Published row sums do not match')
    print('M869: all 256 exact row sums match. Minimum on [3,255] =',bound,
          'at degrees',[n for n in range(3,256) if values[n]==bound])
if __name__=='__main__': main()
