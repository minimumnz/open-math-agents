"""Compute both diagonal conventions exactly and independently check the first terms."""
from flint import fmpq_series, ctx
from sys import argv

def diagonal(t,limit):
    values=[1]
    for n in range(1,limit+1):
        ctx.cap=n+1
        x=fmpq_series([0,1])
        partial=fmpq_series(values)
        p=partial**(n+t)
        diagonal_term=(p/(1+x*p)**(n+t))[n]
        new=-diagonal_term/(n+t)
        values.append(new)
    return values

if __name__=='__main__':
    for t in (0,1):
        values=diagonal(t,int(argv[1]))
        print(t, values[:12], flush=True)
        assert values[:6] == ([1,1,2,8,42,238] if t == 0 else [1,1,3,17,131,1204])
