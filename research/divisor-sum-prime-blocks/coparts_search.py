from math import isqrt
from flint import fmpz
import sys
def primes(n):
    sieve=bytearray([1])*(n+1);sieve[:2]=b'\x00\x00'
    for i in range(2,isqrt(n)+1):
        if sieve[i]:sieve[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if sieve[i]]
ps=primes(int(sys.argv[1]))
length=int(sys.argv[2])
orders=primes(int(sys.argv[3]))[1:]
rows=[]
for i,p in enumerate(ps):
    possible=[]
    neighbors=ps[max(0,i-length+1):min(len(ps),i+length)]
    for o in orders:
        v=(p**o-1)//(p-1)
        small=set()
        for q in neighbors:
            if v%q:continue
            small.add(q)
            while v%q==0:v//=q
        v=fmpz(v)
        if v>1:
            if v.is_perfect_power():
                for f in primes(v.bit_length()):
                    z=v.root(f)
                    while z**f==v:
                        v=z
                        z=v.root(f)
            if not v.is_probable_prime(): continue
            small.add(int(v))
        possible.append((small,o))
    rows.append(possible)
checked=0
for i,p in enumerate(ps):
    support={p}
    for j in range(i+1,min(len(ps),i+length)):
        support.add(ps[j]);common=None; impossible=False
        for row in rows[i:j+1]:
            choices=[f-support for f,_ in row]
            if any(not c for c in choices):continue
            singles={next(iter(c)) for c in choices if len(c)==1}
            common=singles if common is None else common&singles
            if not common:impossible=True;break
        checked+=1
        if not impossible:
            t=next(iter(common)) if common else 0
            exps=[next(o-1 for f,o in row if f <= support|{t}) for row in rows[i:j+1]]
            print('candidate',p,ps[j],t,exps,flush=True)
print('total blocks',checked,'primes',len(ps),'orders',orders,flush=True)
