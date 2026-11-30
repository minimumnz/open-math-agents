"""Cross-check the half-integer certificate and 2,000 actual orbit hitting times."""
from certificate import D, F, down, up, rational, enclose, expbound, logbound
from decimal import ROUND_CEILING

def read_bound():
    with open('cert80.log') as f:
        return D(f.readline().split()[-1]),D(f.readline().split()[-1])

L,U=read_bound()
L2,U2=enclose(8000,94,7500)
assert max(L,L2)<min(U,U2)
# Read each pair separately, and use the wider union in the independent check.
L,U=min(L,L2),max(U,U2)
N=10**200
checks=0
for h in range(-1,462):
    a=expbound(down.subtract(h,U),down)
    b=expbound(up.subtract(h,L),up)
    assert int(a)==int(b)
    n=int(a)
    if not 2<=n<=N: continue
    checks+=1
    left=rational(F(2*n+1,2)-F(1,3*n),down)
    right=rational(F(2*n+1,2)+F(1,4*n-2),up)
    assert b<left or a>=right,(n,h)
print('half-integer windows excluded:',checks,'on 2..10^200 (also checked offset -1 as a boundary); constant enclosures overlap')
# Independent actual least-time check by dyadic rational interval arithmetic,
# using the original forward map, with rigorous truncation after each step.
S=2**240
for n in range(2,2001):
    a,b=S//n,(S+n-1)//n
    steps=0
    while b<S:
        a += a*a//S
        b += (b*b+S-1)//S
        steps+=1
    assert a>=S
    def estimate(c,ctx):
        return ctx.add(ctx.add(ctx.add(n,logbound(D(n),ctx)),c),rational(F(1,2*n),ctx))
    assert int(estimate(L,down).to_integral_value(rounding=ROUND_CEILING))==steps
    assert int(estimate(U,up).to_integral_value(rounding=ROUND_CEILING))==steps
print('direct forward hitting time agrees for every n=2..2000')
