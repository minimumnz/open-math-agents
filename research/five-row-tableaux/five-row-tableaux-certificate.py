"""An exact certificate for Koutschan's five-row tableau recurrence, OEIS A181199.

Run with Python 3 and SymPy. The first verification takes place over Q(n)
and establishes three rational-function identities. The independent checks
count actual row prefixes and integrate polynomials with rational coefficients.
All published recurrence coefficients are embedded below in ascending degree.
"""

from math import comb
import sympy as s
from sympy.polys.fields import field
from functools import lru_cache
from itertools import product
from fractions import Fraction as F
from math import factorial


def matchings(ids):
    if not ids:
        yield 1, []
        return
    for j in range(1, len(ids)):
        for s, m in matchings(ids[1:j] + ids[j + 1 :]):
            yield (-1) ** (j - 1) * s, [(ids[0], ids[j])] + m


def terms(k):
    """Expand both endpoint Pfaffians and convolve every retained comparison."""
    from collections import defaultdict

    # heavy arrows x_i -> y_i, indices x=0:k, y=k:2k
    terms = defaultdict(int)
    for sx, mx in matchings(list(range(k + (k % 2)))):
        for sy, my in matchings(list(range(k + (k % 2)))):
            ties = [(0, a, b) for a, b in mx if b < k] + [
                (1, a, b) for a, b in my if b < k
            ]
            for mask in range(1 << len(ties)):
                a = list(range(k))
                b = list(range(k, 2 * k))
                shifts = [0] * k
                sg = sx * sy
                for it, (side, i, j) in enumerate(ties):
                    if mask >> it & 1:
                        sg *= 2
                        if side == 0:
                            a[j] = a[i]
                            shifts[j] += 1
                        else:
                            b[i] = b[j]
                            shifts[i] += 1
                    else:
                        sg = -sg
                adj = defaultdict(list)
                for h, (l, r) in enumerate(zip(a, b)):
                    adj[l].append((h, r))
                    adj[r].append((h, l))
                done = set()
                components = []

                def traverse(start):
                    v = start
                    p = []
                    while True:
                        nxt = [(j, z) for j, z in adj[v] if j not in done]
                        if not nxt:
                            break
                        j, v = nxt[0]
                        done.add(j)
                        p.append(shifts[j])
                    return p

                for v in list(adj):
                    if len(adj[v]) == 1 and adj[v][0][0] not in done:
                        p = traverse(v)
                        p[0] += 1
                        p[-1] += 1
                        t = tuple(p)
                        components.append(("p", min(t, t[::-1])))
                for v in list(adj):
                    if v >= k and any(j not in done for j, z in adj[v]):
                        t = tuple(traverse(v))
                        rots = [
                            s[j:] + s[:j]
                            for s in [t, t[::-1]]
                            for j in range(0, len(t), 2)
                        ]
                        components.append(("c", min(rots)))
                terms[tuple(sorted(components))] += sg
    return {a: b for a, b in terms.items() if b}


# A triple represents coefficients of 1, U_3 and U_5.
def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def times(a, c):
    return tuple(x * c for x in a)


def mul(a, b):
    assert not ((a[1] or a[2]) and (b[1] or b[2]))
    return times(a, b[0]) if (a[1] or a[2]) else times(b, a[0])


def evaluator(N, one):
    """Reduce pinned paths at reference width N using the paper's raising identity."""
    zero = one - one
    basis = [(one, zero, zero), (zero, one, zero), (zero, zero, one)]

    @lru_cache(None)
    def path(v):
        k = len(v)
        result = (zero, zero, zero)
        if k == 1:
            c = v[0]
            mult = one
            if c >= 0:
                for h in range(1, c + 1):
                    mult /= N + h
            else:
                for h in range(c + 1, 1):
                    mult *= N + h
            return times(basis[0], mult)
        if v > v[::-1]:
            return path(v[::-1])
        if k % 2:
            base = k - 7
            assert min(v) >= base, (v, base)
            if max(v) == base:
                return basis[(k - 1) // 2]
        idx = v.index(max(v))
        p = list(v)
        p[idx] -= 1
        weights = [N + c + 1 for c in p]
        total = sum(weights)
        if k % 2:
            result = times(path(tuple(p)), one / total)
        for j in range(k - 1):
            left = p[: j + 1]
            right = p[j + 1 :]
            left[-1] += 1
            right[0] += 1
            coeff = ((one if j < idx else zero) - sum(weights[j + 1 :]) / total) * (
                -1
            ) ** (j + 1)
            result = add(
                result, times(mul(path(tuple(left)), path(tuple(right))), coeff)
            )
        return times(result, (-1) ** idx)

    def value(k, shift, ts):
        ans = times(basis[0], 0)
        for components, coeff in ts.items():
            acc = basis[0]
            for tag, v in components:
                p = tuple(shift - 2 + j for j in v)
                if tag == "p":
                    x = path(p)
                else:
                    x = times(basis[0], 0)
                    for j in range(0, len(p), 2):
                        x = add(x, path(p[j:] + p[:j]))
                    x = times(x, one / (len(p) * N + sum(p) + len(p)))
                acc = mul(acc, x)
            ans = add(ans, times(acc, coeff))
        return times(ans, one / factorial(k))

    return value, path


n = s.Symbol("n")


def source_operator():
    rows = [
        [
            -1955476131840000,
            -63648378993024000,
            -741053775573072000,
            -3786336184519418400,
            -4164572245983354000,
            50659883589633480000,
            287451684545552357400,
            636683159319718432950,
            137938723744711062025,
            -2939043132148536240125,
            -8286574686873965937675,
            -10194279640807866585325,
            -402145131453110025925,
            22062358746019065041625,
            45852451928195503989775,
            56299718748713704703275,
            48979648348500818720400,
            31864296968099680400000,
            15778539741484586300000,
            5945970790737296250000,
            1681186856686987000000,
            345944065429000000000,
            48961528572000000000,
            4264129160000000000,
            172319840000000000,
        ],
        [
            -11675822070528000,
            -237325686899817600,
            -1944979374144270960,
            -8530799121317090160,
            -22111096426133388120,
            -32591487593951103240,
            13702793347108849005,
            374656200582226441995,
            1842517904152300277100,
            5423917766902444363260,
            10077999238136830979430,
            10267537038432771658890,
            -1133676524386070815620,
            -24089290561113450860700,
            -47283979756521929258235,
            -56830970186790218900925,
            -48941596096213644800280,
            -31676548296477261408720,
            -15645806158853507982240,
            -5889356774364315826800,
            -1664642066057322358080,
            -342582153730031040000,
            -48503609049703680000,
            -4226335626739200000,
            -170886138931200000,
        ],
        [
            13256498610432000,
            293341891607654400,
            2625299838485009280,
            12082258641414351456,
            25945339873656330288,
            -17082130903836529824,
            -294798345680371681872,
            -994518593202104271810,
            -1953164319095498267089,
            -2457183973911417588619,
            -1778898032523173975997,
            -84629796331219152755,
            1505886783126909912061,
            1992497519783307014511,
            1404372910331770610513,
            515124322225495114625,
            -45510140795018408064,
            -190465867629358662944,
            -133513468147731675872,
            -56788697034699579600,
            -16574728936240560064,
            -3365706587401153024,
            -458254921996695552,
            -37811992743612416,
            -1434177498693632,
        ],
        [
            374799591936000,
            7632174285187200,
            60733311232333680,
            234876664422157104,
            330328798460411832,
            -986265091845846936,
            -6356132212289524533,
            -16820766699840603135,
            -27292308801513072036,
            -27690660842490534516,
            -12526518739691065758,
            11372398706314079190,
            29934872712270929484,
            34434295311078804564,
            27154917994654657947,
            16127115851019083025,
            7457888507844487944,
            2717196006939671664,
            779885516653358112,
            174680661719156400,
            29938306575918144,
            3794888432193024,
            335399700375552,
            18459482812416,
            476429893632,
        ],
    ]
    return [sum(c * n**i for i, c in enumerate(row)) for row in rows]


def res(kk, N, one, poly, convert):
    ev, path = evaluator(N, one)
    vals = []
    total = (one * 0,) * 3
    for j, p in enumerate(poly):
        value = ev(kk, j, terms(kk))
        for i in range(1, kk * j + 1):
            value = times(value, kk * N + i)
        total = add(total, times(value, convert(p)))
        vals.append(value)
    return total, vals


def literal(k, width):
    """Count valid fillings by the exact recurrence for partial row lengths."""

    @lru_cache(None)
    def completions(v):
        if min(v) == width:
            return 1
        return sum(
            completions(v[:i] + (x + 1,) + v[i + 1 :])
            for i, x in enumerate(v)
            if x < width and (i == 0 or v[i - 1] >= min(width, x + 2))
        )

    return completions((0,) * k)


def pinned(v):
    """Evaluate the divided-power integral directly using polynomial convolution."""
    f = [F(0)] * v[0] + [F(1, factorial(v[0]))]
    for p in v[1:]:
        g = [
            (-1) ** i * sum(c * comb(j, i) for j, c in enumerate(f) if j >= i)
            for i in range(len(f))
        ]
        f = [F(0)] * (p + 1) + [
            c * F(factorial(i), factorial(i + p + 1)) for i, c in enumerate(g)
        ]
    return sum(f)


if __name__ == "__main__":
    K, N = field("n", s.QQ)
    result, _ = res(5, N, K.one, source_operator(), K.from_expr)
    assert all(value == 0 for value in result)
    print("Published recurrence over Q(n):", result)

    kk = 5
    P = source_operator()
    vals = [literal(kk, i) for i in range(1, 14)]
    print("First 13 counts", vals)
    for i in range(1, 8):
        assert sum(int(p.subs(n, i)) * vals[i + j - 1] for j, p in enumerate(P)) == 0
    for k in (2, 3, 4, 5):
        for i in [7, 8, 9]:
            ev, _ = evaluator(F(i), F(1))
            row = ev(k, 0, terms(k))
            bases = [1] + [factorial(i) ** l * pinned([i + l - 7] * l) for l in [3, 5]]
            actual = sum(x * y for x, y in zip(row, bases)) * F(
                factorial(k * i), factorial(i) ** k
            )
            assert actual == literal(k, i), (k, i, actual)
    print("All row-word, integral and finite-width checks passed.")


# Mixed-height verification for the two remaining hypotheses in the Lean reduction.
def verify_mixed_identity():
    field_q, width = field("n", s.QQ)
    evaluate, _ = evaluator(width, field_q.one)
    five = evaluate(5, 0, terms(5))
    three = evaluate(3, 0, terms(3))
    next_five = times(
        evaluate(5, 1, terms(5)),
        field_q.from_expr(s.prod(5 * n + i for i in range(1, 6))),
    )
    next_three = times(
        evaluate(3, 1, terms(3)),
        field_q.from_expr(s.prod(3 * n + i for i in range(1, 4))),
    )
    unit = (field_q.one, field_q.zero, field_q.zero)
    c = (
        12608 * n**9
        + 55376 * n**8
        + 107088 * n**7
        + 131892 * n**6
        + 126792 * n**5
        + 58923 * n**4
        + 463 * n**3
        - 7385 * n**2
        - 1791 * n
        - 126
    ) / (
        24
        * (n + 1) ** 4
        * (2 * n - 1) ** 2
        * (2 * n + 1) ** 2
        * (3 * n + 1)
        * (3 * n + 2)
        * (4 * n - 1)
        * (4 * n + 1)
        * (4 * n + 3)
    )
    d = -(
        25216 * n**8
        + 9888 * n**7
        - 14496 * n**6
        + 11208 * n**5
        + 23832 * n**4
        + 7383 * n**3
        - 1522 * n**2
        - 939 * n
        - 90
    ) / (
        6
        * (n + 1) ** 2
        * (2 * n - 1)
        * (2 * n + 1)
        * (3 * n + 1)
        * (3 * n + 2)
        * (4 * n - 1)
        * (4 * n + 1)
        * (4 * n + 3)
    )
    sun = (7 * n + 1) / (2 * (n + 1) ** 2 * (2 * n - 1) * (2 * n + 1))
    assert add(next_three, three) == times(unit, field_q.from_expr(sun))
    assert add(next_five, times(five, -1)) == add(
        times(unit, field_q.from_expr(c)), times(three, field_q.from_expr(d))
    )
    for width in range(1, 7):
        m3 = F(factorial(3 * width), factorial(width) ** 3)
        m5 = F(factorial(5 * width), factorial(width) ** 5)
        a3 = literal(3, width)
        assert literal(3, width + 1) + a3 == sun.subs(n, width) * m3
        assert literal(5, width + 1) - literal(5, width) == m5 * (
            c.subs(n, width) + d.subs(n, width) * a3 / m3
        )
    print(
        "Verified the three-row and mixed five-row identities at all positive widths."
    )


if __name__ == "__main__":
    verify_mixed_identity()
