"""Enclose the normalized central half-Mellin moments for d=4740013.
Requires python-flint and a C++20 compiler. Run this file directly with Python.
"""
from math import factorial, isqrt
from pathlib import Path
import subprocess
import tempfile

from flint import arb, ctx

ctx.prec = 200
D = 4740013
assert D == 1423 * 3331
k = 2 * arb.pi() / (arb(27).sqrt() * D)
mesh = arb(1) / 8
end = 20
nodes = []
parameters = []
for j in range(8 * end + 1):
    x = j * mesh
    u = k * x.exp()
    q = (-u).exp()
    delta = (1 - q) * (1 << 62)
    lo = int(delta.lower().floor().unique_fmpz())
    hi = int(delta.upper().ceil().unique_fmpz())
    # Positivity gives delta <= 1 even if a ball overhangs the endpoint.
    hi = min(hi, 1 << 62)
    n = int((72 / u).upper().ceil().unique_fmpz())
    nodes.append(f'{n} {lo} {hi}')
    parameters.append((x, u, q, n))

with tempfile.TemporaryDirectory() as tmp:
    executable = Path(tmp) / 'horner'
    subprocess.run(['c++', '-std=c++20', '-O3', '-fsanitize=undefined',
                    '-fno-sanitize-recover=all', str(Path(__file__).with_suffix('.cpp')),
                    '-o', str(executable)], check=True)
    result = subprocess.run([str(executable)], input='\n'.join(nodes)+'\n', text=True,
                            check=True, stdout=subprocess.PIPE).stdout.splitlines()
assert len(result) == len(nodes)

# For u>=1 there are at most 72 coefficients. Independently enumerate their
# norm fibers and use Arb on these short sums to retain relative precision.
small = [0]*73
for n in range(1, len(small)):
    radius = isqrt(4*n//3)
    a = sum(x for x in range(-radius, radius+1) for y in range(-radius, radius+1)
            if x%3 == 1 and y%3 == 0 and x*x-x*y+y*y == n)
    for p in (1423, 3331):
        r = pow(n, (p-1)//2, p)
        a *= -1 if r == p-1 else r
    small[n] = a

moments = {}
for j in (0, 2, 4):
    samples = arb(0)
    for (x, u, q, n), line in zip(parameters, result):
        lo, hi = map(int, line.split())
        fourier = arb(lo).union(arb(hi)) / (1 << 45)
        if u >= 1:
            direct = arb(0)
            for index in range(n, 0, -1):
                direct = q * (small[index] + direct)
            assert direct.overlaps(fourier)
            fourier = direct
        # |a_i| <= 3i. Sum the two geometric tails from n+1 exactly.
        tail = 3 * (-(n+1)*u).exp() * ((n+1)/(1-q) + q/(1-q)**2)
        weight = mesh/2 if x == 0 else mesh
        samples += weight * (x**j if j else 1) * u * (fourier + arb(0, tail.upper()))

    # The even function k*exp(z)*theta(exp(z))*z^j extends throughout
    # |Im z| <= 1 by Fricke reflection. For Re z>=0, use cos(1)>1/2 and
    # sum n exp(-nv) = (2 sinh(v/2))^-2 <= v^-2. Both half-lines have
    # bound (12/k)*exp(-|x|)*(|x|+1)^j. The real-line trapezoid theorem
    # gives 2M/(exp(2*pi/h)-1), halved here for a half-line moment.
    boundary = (24/k) * sum(factorial(j)//factorial(j-r) for r in range(j+1))
    alias = boundary / ((2 * arb.pi() / mesh).exp() - 1)
    # Past x=end, u>=u0*(1+x-end). Separating e^(-u/2) in each term
    # gives |u*theta|<=12*e^(-u/2)/u. Also x^j<=end^j*e^(j*(x-end)/end).
    u0 = k * arb(end).exp()
    assert u0 > 100 and arb(1).cos() > arb(1)/2
    first = 12 * (-u0/2).exp() * end**j / u0
    ratio = (-mesh*(u0/2-arb(j)/end)).exp()
    spatial = mesh * first * ratio / (1-ratio)
    value = samples + arb(0, (alias + spatial).upper())
    print(f'k M{j} = {value.str(20)}', flush=True)
    moments[j] = value
    if j == 0:
        # L(1)=2*k*M0 and d*|L(1)|² is omega² times a nonnegative integer.
        # The period omega is at least 1/16 (BSDFermatCentralEnclosure.period_lower).
        assert D*(2*value.abs_upper())**2 < arb(1)/256
    elif j == 2:
        assert value.contains(0) and value.abs_upper() < arb("2e-11")
    else:
        assert (value - arb("11694.16759861")).abs_upper() < arb("7.2e-9")

# For F(z)=k*completed(1+z)/2, the even Taylor coefficients are k*Mj/j!.
# On x>=0, |k exp(x) theta(exp(x))| <= (3/k)*exp(-x).
# Consequently each coefficient is at most 3/k in absolute value.
# The exact central gap test removes the constant coefficient.
for radius in (arb(1)/5000000, arb(1)/200):
    quadratic = moments[2].abs_upper() / (2*radius**2)
    higher = (3/k) * radius**2 / (1-radius**2)
    assert quadratic + higher < moments[4]/24
    print(f'Rouche circle r={radius}: four zeros counted with multiplicity')
