"""Rigorous finite rounding test for OEIS A340745, using only the standard library."""
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as F
from math import comb
import sys

down = Context(prec=550, rounding=ROUND_FLOOR)
up = Context(prec=550, rounding=ROUND_CEILING)

def rational(q, ctx):
    return ctx.divide(D(q.numerator), D(q.denominator))

def coeffs(order):
    p = [F(0)]
    for n in range(2, order + 2):
        a = F((-1)**n * (n-1), n)
        for i in range((n+1)//2, n-1):
            a -= p[i] * comb(i, n-i)
        p.append(a/(n-1))
    assert p[1:5] == [F(1,2),-F(1,3),F(13,36),-F(113,240)]
    return p

def advance(w, ctx):
    z = ctx.add(ctx.multiply(w,w),ctx.multiply(4,w))
    s = ctx.sqrt(z)
    s = ctx.next_minus(s) if ctx is down else ctx.next_plus(s)
    return ctx.divide(ctx.add(w,s),2)

def logbound(x, ctx):
    y = ctx.ln(x)
    return ctx.next_minus(y) if ctx is down else ctx.next_plus(y)

def enclose(steps, order, cutoff):
    p = coeffs(order)
    wl = wh = D(1)
    for _ in range(steps):
        wl, wh = advance(wl,down), advance(wh,up)
    assert wl >= cutoff > 1
    xl, xh = down.divide(1,wh), up.divide(1,wl)
    # For x<=1/cutoff the residual divided by x^(order+2)
    # is bounded by the geometric tail and the discarded polynomial terms.
    B = F(cutoff,cutoff-1)
    for n in range(order+2, 2*order+1):
        a = sum(p[i]*comb(i,n-i) for i in range((n+1)//2,order+1))
        B += abs(a)*F(1,cutoff)**(n-order-2)
    # Sum x_j^(order+2) using x_(j-1)^(order+1)-x_j^(order+1)
    # >= (order+1)*x_j^(order+2).
    err = rational(B*F(1,cutoff)**(order+1)/(order+1),up)
    pl = ph = D(0)
    lo = hi = D(1)
    for a in p[1:]:
        lo, hi = down.multiply(lo,xl),up.multiply(hi,xh)
        pl = down.add(pl,down.multiply(rational(a,down),lo if a>=0 else hi))
        ph = up.add(ph,up.multiply(rational(a,up),hi if a>=0 else lo))
    L = down.subtract(down.subtract(down.subtract(down.subtract(steps,wh),logbound(wh,up)),ph),err)
    U = up.add(up.subtract(up.subtract(up.subtract(steps,wl),logbound(wl,down)),pl),err)
    return L,U

def expbound(x,ctx):
    y=ctx.exp(x)
    return ctx.next_minus(y) if ctx is down else ctx.next_plus(y)

def scan(L,U,power):
    # If 0 < f(n)-h <= 1/(3n^2) with f(n)=log(n)+c+1/(2n),
    # then n<exp(h-c)<n+1. For n>=2, f(n)-1/(3n^2)>-1.
    top=10**power
    hmax=int(up.add(up.add(logbound(D(top),up),U),D('0.25')).to_integral_value(rounding=ROUND_CEILING))
    assert down.add(logbound(D(2),down),L)>-1
    candidates=0
    for h in range(hmax+1):
        a=expbound(down.subtract(h,U),down)
        b=expbound(up.subtract(h,L),up)
        assert int(b)-int(a)<=1
        for n in range(max(2,int(a)),min(top,int(b))+1):
            candidates+=1
            offset=F(1,2*n)
            low=down.subtract(down.add(down.add(logbound(D(n),down),L),rational(offset,down)),h)
            high=up.subtract(up.add(up.add(logbound(D(n),up),U),rational(offset,up)),h)
            assert high<=0 or low>rational(F(1,3*n*n),up),(h,n,low,high)
    print('upper input 10^',power,'offsets 0 through',hmax,'candidate inputs',candidates,'possible crossings 0')

if __name__=='__main__':
    L,U=enclose(*map(int,sys.argv[1:4]))
    print('c lower',L,'\nc upper',U,'\nwidth',up.subtract(U,L),flush=True)
    scan(L,U,int(sys.argv[4]))
