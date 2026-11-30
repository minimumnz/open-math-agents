"""Integer-only exhaustive cofactor certificate for the A384669 endpoint."""
from math import comb, prod

P = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
     53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103)
S = 5489383369577814070282003044960000
T = 5437103527962787269612650635008000
S_exponents = (9, 6, 5, 4, 3) + (2,) * 14
T_exponents = (12, 5, 4, 3, 3, 3) + (2,) * 13

def cofactor(es):
    return prod(p ** (e - 1) for p, e in zip(P, es))

def score(es):
    d = prod(es)
    return d, sum(d // e - d for e in es)

assert P == tuple(p for p in range(2, 104) if all(p % i for i in range(2, p)))
assert prod(P) > S and cofactor(S_exponents) == S and cofactor(T_exponents) == T
best, witness, checked, ties = (0, 0), 0, 0, 0

def visit(i, max_b, s, d, a):
    global best, witness, checked, ties
    checked += 1
    if (d, a) > best:
        best, witness, ties = (d, a), s, 1
    elif (d, a) == best:
        ties += 1
    child = s
    for b in range(1, max_b + 1):
        child *= P[i]
        if child >= S:
            break
        visit(i + 1, b, child, d * (b + 1), a * (b + 1) - d * b)

visit(0, S.bit_length(), 1, 1, 0)
assert best == score(T_exponents) < score(S_exponents)
print("canonical cofactors below S:", checked)
print("maximum (D,A), multiplicity, witness:", best, ties, witness)
print("score of S:", score(S_exponents))
cs = [comb(18,j) + 2*comb(8,j) - comb(16,j) - comb(13,j) - comb(5,j)
      for j in range(19)]
assert cs[:2] == [0, 0] and min(cs[2:]) > 0
print("positive coefficients in degrees 2 through 18:", cs[2:])
