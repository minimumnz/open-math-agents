"""Check explicit quadratic twists of 234446.a1 that preserve a finite Euler prefix.

Run with PARI/GP. The optional --central check uses python-flint (Arb) and
the weight-two approximate functional equation with its sign equal to +1.
"""

import argparse
from subprocess import run


def pari(gp, program, stack="256M"):
    result = run([gp, "-fq", "-s", stack], input=program + "\nquit\n",
                 text=True, capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    return result.stdout.strip()


def check_descent(gp):
    program = r"""
check(b,msg)=if(!b,error(msg));
setrand(1); E=ellinit([1,-1,0,-79,289]); f=4*x^3-3*x^2-316*x+1156;
check(polisirreducible(f) && poldisc(f)==2^6*117223,"2-division field");
check(ellrank(E)[1..3]==[4,4,0],"base rank");
check(ellglobalred(E)[1]==2*117223 && E.disc>0 && #ellisomat(E,0,1)[1]==1,"optimal singleton isogeny class");
{
  foreach([[8089,16,2],[13729,16,0],[601969,30,2],[1433041,36,0]], row,
    my(q=row[1], bound=row[2], r=row[3], T=ellminimalmodel(elltwist(E,q)));
    check(isprime(q) && q%8==1 && kronecker(q,117223)==1,"bad places");
    check(polrootsmod(f,q)==[]~,"ramified twist has rational local 2-torsion");
    check(ellglobalred(T)[1]==234446*q^2 && ellrootno(T)==1,"conductor or sign");
    check(ellan(E,bound)==ellan(T,bound),"prefix");
    check(ellrank(T)[1..3]==[r,r,4-r],"rank or pairing");
    check(T.c4==q^2*E.c4 && T.c6==q^3*E.c6,"minimal differential scaling");
    if(q==13729,check(ellglobalred(T)[3]==2 && elltors(T)[1]==1,"rank-zero BSD factors"));
    my(A=ellan(E,101), C=ellan(T,101), first=0);
    for(n=1,101,if(A[n]!=C[n],first=n;break));
    check(first>bound,"first discrepancy");
    print("twist ",q,": rank ",r,", Sel2 dimension 4, first differing coefficient ",first)
  );
}
"""
    program += r"""
D=5033; T=ellminimalmodel(elltwist(E,D));
check(factor(D)==[7,1;719,1] && D%8==1 && kronecker(D,117223)==1,"twist by 5033");
check(!#polrootsmod(f,7) && !#polrootsmod(f,719),"silent ramified primes");
check(T[1..5]==[1,-1,0,-2005905610,34323568995848],"minimal model");
check(ellglobalred(T)[1]==234446*D^2 && ellrootno(T)==1 && elltors(T)[1]==1,"global data");
check(ellrank(T)[1..3]==[0,4,0],"expected full radical");
check(T.c4==D^2*E.c4 && T.c6==D^3*E.c6 && ellglobalred(T)[3]==2,"BSD factors");
print("twist 5033: four common 2-Selmer classes and pairing zero; the --central calculation determines arithmetic rank");
"""
    print(pari(gp, program))


def central_value(gp, q, limit):
    from flint import arb, ctx, fmpz_poly

    ctx.prec = 160
    scale = 1 << 72
    u = (-2*arb.pi() / (arb(234446).sqrt()*q)).exp()
    rounded = int((u*scale).floor().unique_fmpz())
    assert 0 < rounded < scale and arb(rounded)/scale <= u < arb(rounded+1)/scale
    program = rf"""
E=ellinit([1,-1,0,-79,289]); p={q}; S={scale}; delta=S-{rounded}; N={limit};
A=ellan(E,N); chi=vector(p,j,kronecker(j-1,p)); h=0;
forstep(n=N,1,-1,h=h-(h*delta\S)+(S*A[n]*chi[(n%p)+1]\n));
print(h-(h*delta\S));
"""
    approx = 2*arb(int(pari(gp, program, "2G"))) / scale
    # At most two roundings per Horner step. The coefficient bound |a_n|<=2n
    # makes the entire polynomial 4/(1-u)^2-Lipschitz after the outer factor 2.
    rounding = arb(4*(limit+1))/scale
    weight = 4/(arb(scale)*(1-u)**2)
    tail = 4*u**(limit+1)/(1-u)
    total = approx + arb(0, rounding+weight+tail)
    assert total > 0, total
    print(f"twist {q}: L(1) in {total}; tail at most {tail}")
    # The real periods of the Néron differential are integer multiples of omega.
    roots = fmpz_poly([1156,-316,-3,4]).complex_roots()
    assert len(roots) == 3 and all(m == 1 and z.imag.is_zero() for z, m in roots)
    e3, e2, e1 = sorted(z.real for z, _ in roots)
    omega = arb.pi() / (e1-e3).sqrt().agm((e1-e2).sqrt())
    ratio = arb(q).sqrt()*total/omega
    multiple = ratio.unique_fmpz()
    assert multiple is not None and multiple > 0, ratio
    # The twist modular symbol is a closed integral cycle. Its real period
    # ratio is an integer by semistable optimality of the base (see proof).
    assert multiple % 4 == 0
    print(f"twist {q}: exact real-period multiple {multiple}, BSD-predicted Sha order {multiple//4}")


def second_derivative(gp):
    """Certify the rank-two twist by 8089 using Poisson quadrature for its completed L-series."""
    from flint import arb, ctx

    ctx.prec = 160
    q, scale = 8089, 1 << 72
    alpha = 2*arb.pi()/(q*arb(234446).sqrt())
    spacing, strip, stop = arb(1)/4, arb(1), 35
    # On the strip boundary the even integrand z² exp(z) f(exp z) has
    # L¹ norm <=4(2+strip²)/(alpha*cos(strip))². See the Mellin certificate.
    boundary = 4*(2+strip**2)/(alpha*strip.cos())**2
    error = 2*boundary/((2*arb.pi()*strip/spacing).exp()-1)
    error += 4*(stop**2+2*stop+2)*arb(-stop).exp()/alpha**2
    samples = []
    for i in range(1, 4*stop+1):
        x = i*spacing
        t = x.exp()
        z = (-alpha*t).exp()
        count = max(1,int(40/float(alpha*t)))
        r = int((z*scale).floor().unique_fmpz())
        assert arb(r)/scale <= z < arb(r+1)/scale
        weight = 2*spacing*x*x*t
        tail = 2*z**(count+1)*((count+1)/(1-z)+z/(1-z)**2)
        poly_error = arb(count+1)/scale + 2*(1+z)/(scale*(1-z)**3)
        error += weight*(tail+poly_error)
        samples.append((count,r,weight))
    counts = ",".join(str(n) for n,_,_ in samples)
    data = ",".join(str(scale-r) for _,r,_ in samples)
    program = rf"""
E=ellinit([1,-1,0,-79,289]);p={q};S={scale};N=[{counts}];D=[{data}];
A=ellan(E,vecmax(N));chi=vector(p,j,kronecker(j-1,p));
for(n=1,#A,A[n]=A[n]*chi[n%p+1]);
for(i=1,#N,my(h=0,d=D[i]);forstep(n=N[i],1,-1,h=h-(h*d\S)+A[n]*S);print(h-(h*d\S)));
"""
    values = list(map(int,pari(gp,program,"2G").splitlines()))
    assert len(values) == len(samples)
    approx = sum(weight*value/scale for (_,_,weight),value in zip(samples,values))
    enclosure = alpha*(approx + arb(0,error.upper()))
    assert enclosure > 0, enclosure
    print(f"twist {q}: L''(1) in {enclosure}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--central", action="store_true", help="also certify L(1) for 5033 and 13729, and the second derivative for 8089")
    args = parser.parse_args()
    check_descent(args.gp)
    if args.central:
        central_value(args.gp, 5033, 8000000)
        central_value(args.gp, 13729, 22500000)
        second_derivative(args.gp)
