"""Rigorous interval bounds for the Gaussian objectives of Minzer, Sah and Sawhney."""
from flint import arb, acb, ctx
from functools import lru_cache
from fractions import Fraction
import sys
def reset_precision(bits):
    global gamma, pi, rootpi
    ctx.prec = bits
    gamma = arb('0.2484195')
    pi = arb.pi()
    rootpi = pi.sqrt()
    if 'maxbound' in globals():
        maxbound.cache_clear()
reset_precision(100)
def ball(q):
    return arb(q.numerator) / q.denominator
def H(b):
    return -b*b.log()-(1-b)*(1-b).log()
def probability(b,z):
    """Integrate from the zero threshold, where the answer is an angle."""
    a = ((1-b)/b).sqrt()
    f0 = (1/a).atan()/pi
    def integrand(t,analytic):
        return (-(t*t)).exp()*(a*t).erfc()
    integral = acb.integral(integrand,0,z)
    assert integral.imag.contains(0)
    return f0-integral.real/rootpi, -(-z*z).exp()*(a*z).erfc()/rootpi
def objective(b,w,x):
    f,df=probability(b,x+gamma)
    assert f>0,(b,w,x,f)
    return -2*x*x+2*w*f.log(), -4*x+2*w*df/f
def candidate(bq,wq):
    b,w=ball(bq),ball(wq)
    # Fixed candidate chosen approximately; only the rigorous tangent bound matters.
    left,right=-1.,0.
    for _ in range(12):
        x=(left+right)/2
        _,gr=objective(b,w,arb(x))
        if gr>0:left=x
        else:right=x
    return Fraction((left+right)/2)

def tangent_at(bq,wq,xq):
    val,gr=objective(ball(bq),ball(wq),ball(xq))
    return val+gr*gr/8
@lru_cache(maxsize=16384)
def maxbound(bq,wq):
    return tangent_at(bq,wq,candidate(bq,wq))

def upper(l,u):
    return 2*arb(2).log()+2*H(ball(u))+maxbound(u,l)+maxbound(1-l,1-u)
def check(l,u,tol,stats):
    val=upper(l,u)
    if val<tol:
        stats.append((l,u,val));return
    if (u-l)<Fraction(1,10**12):
        raise ArithmeticError((l,u,val))
    mid=(l+u)/2
    check(l,mid,tol,stats);check(mid,u,tol,stats)
if __name__=='__main__':
    l,u,tol=[Fraction(x) for x in sys.argv[1:4]]
    stats=[]
    check(l,u,ball(tol),stats)
    best=max(stats,key=lambda row:float(row[2].upper()))
    print('Certified',l,u,'upper bound',tol,'boxes',len(stats),'largest enclosure',best,flush=True)
