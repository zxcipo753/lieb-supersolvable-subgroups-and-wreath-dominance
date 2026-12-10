from fractions import Fraction as F
from math import comb, factorial, isqrt
from functools import lru_cache
from random import Random
from collections import defaultdict


def check(ok, msg):
    if not ok:
        raise RuntimeError(str(msg))


def cd(n, d):
    return (n + d - 1) // d


def fall(n, r):
    if r < 0 or r > n:
        return 0
    return factorial(n) // factorial(n-r)


def E(n, k):
    if k < 0 or 2*k > n:
        return 0
    return fall(n, 2*k) // (2**k * factorial(k))


@lru_cache(None)
def counts(b):
    if b == 0:
        return (1,)
    res = [0] * (b//2 + 1)
    for j in range(1, b+1):
        c = fall(b-1, j-1)
        for k, num in enumerate(counts(b-j)):
            res[k+j//2] += c*num
    check(sum(res) == factorial(b), ("cycle count", b))
    return tuple(res)


def old_frame(b):
    return cd(2**(b-1)-1, b-1)


def old_match(b):
    return cd(comb(b, 2)+2*comb(b, 3), b//2)


def tri_data(b):
    h = 1 + isqrt(4*b-7)  # ceil(sqrt(4*b-6))
    alpha = F(h*h + 4*b-6, 3*h)
    beta = F(4, 3*h)
    return alpha, beta


@lru_cache(None)
def tri_threshold(b):
    if b < 4:
        return old_match(b)
    alpha, beta = tri_data(b)
    N = counts(b)
    m = b//2

    def ok(s):
        return (m*s >= (1+alpha)*E(b, 1)
                and comb(m, 2)*s*s >= N[2]+beta*E(b, 2)
                and all(comb(m, k)*s**k >= N[k]
                        for k in range(3, m+1)))

    lo, hi = 0, 1
    while not ok(hi):
        hi *= 2
    while hi-lo > 1:
        mid = (hi+lo)//2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    check(ok(hi) and not ok(hi-1), ("triangle threshold", b))
    return hi


@lru_cache(None)
def full(b):
    return min(old_frame(b), old_match(b), tri_threshold(b))


ROWS = (
    (1, 874), (2, 451), (3, 334), (4, 280), (5, 208),
    (6, 190), (7, 172), (8, 163), (9, 154), (10, 145),
    (15, 100), (31, 73), (63, 46), (80, 19), (179, 5),
)


def min_a(b):
    return next(a for a, start in ROWS if b >= start)


def small_full(a, b):
    return b <= 40 and a >= full(b)


def maroti(b):
    h = b.bit_length()-1
    U = b
    for i in range(h):
        U *= b - (1 << i)
    return U


def order_pass(b, d):
    U = maroti(b)
    e = cd(b, 9)
    D = d**e
    if U <= D:
        return True
    f = b-3*e
    if f <= 0:
        return False
    # U/[f(D-1)] + U/(dD-1) <= 1
    return U*((d*D-1) + f*(D-1)) <= f*(D-1)*(d*D-1)


def mathieu_pass(b, G, d):
    e = cd(b, 9)
    if G <= d**e:
        return True
    total = F(G, d**5-1)
    for j in range(e, 5):
        f = max(0, b-3*j)
        r = min(4, f)
        total += F(G, fall(f, r)*(d**j-1))
    return total <= 1


def check_order_and_mathieu():
    check(2**11 >= 9*12**2 and 2*12**2 >= 13**2, "dyadic tail")
    # The induction step 2(h+1)^2 >= (h+2)^2 persists for h >= 11.
    mat = {11: 7920, 12: 95040, 23: 10200960, 24: 244823040}
    for a, start in ROWS:
        for b in range(start, 2048):
            if small_full(a, b):
                continue
            check(order_pass(b, a+1), ("normal order", a, b))
            if b in mat:
                check(mathieu_pass(b, mat[b], a+1), ("Mathieu", a, b))


@lru_cache(None)
def letters(m):
    der = [1, 0]
    for s in range(2, m+1):
        der.append((s-1)*(der[-1]+der[-2]))
    out = [(s, comb(m, s)*der[s]) for s in range(m+1) if der[s]]
    check(sum(c for _, c in out) == factorial(m), ("support count", m))
    return tuple(out)


def fixed_hist(m, k):
    v = comb(m, k)
    hist = defaultdict(int)
    for s, num in letters(m):
        if s == 0:
            f = v
        else:
            f = min(v - cd(v*s*(m-k), m*(m-1)),
                    v - 2*comb(m-2, k-1))
            if k == 1:
                f = min(f, m-s)
            if k == 2:
                f = min(f, comb(m-s, 2) + s//2)
        check(0 <= f <= v and (f < v or s == 0), ("fixed", m, k, s))
        hist[f] += num
    return hist


def product_finite_pass(m, k, l, v, b, d):
    fm = factorial(m)
    size = fm**l * factorial(l)
    H = fixed_hist(m, k)
    fbase = max(f for f in H if f < v)*v**(l-1)
    ftop = b//v if l > 1 else 0
    e0 = cd(b-max(fbase, ftop), 3)
    if size <= d**e0:
        return True

    # Keys are upper bounds on fixed tuples, not claimed exact motions.
    B = {1: 1}
    for _ in range(l):
        Y = defaultdict(int)
        for f, num in H.items():
            for ff, c in B.items():
                Y[f*ff] += c*num
        B = Y
    check(B.pop(b, 0) == 1, ("identity", m, k, l))
    if l > 1:
        B[ftop] = B.get(ftop, 0) + (factorial(l)-1)*fm**l
    check(sum(B.values())+1 == size, ("histogram mass", m, k, l))
    # Round each summand UP to a dyadic rational, avoiding huge LCMs.
    p = 48
    score = 0
    for f, num in B.items():
        j = cd(b-f, 3)
        check(j >= 1 and num > 0, "invalid bucket")
        if j*(d.bit_length()-1) >= num.bit_length()+p:
            score += 1
        else:
            score += cd(num << p, d**j-1)
    return score <= 1 << p


def check_products():
    # Base cases for the increasing tail inequalities in the proof
    check(2**14 >= 6*16**2 and 2*16**2 >= 17**2, "l tail")
    check(256 >= 6*3**2 and 256*3**2 >= 4**2, "m tail")
    check(2**8-1 >= 12*(8+5), "dyadic m tail")
    check(2*(F(1, 55)+F(1, 8)) < 1, "product geometric sum")
    cases = 0
    for m in range(2, 256):
        for k in range(1, m//2+1):
            v = comb(m, k)
            for l in range(1, 16):
                if k == 1 and l == 1:
                    continue
                b = v**l
                if b < 5:
                    continue
                ml = m*l
                if b >= 6*ml*(8*ml-1).bit_length():
                    continue
                a = min_a(b)  # all later applicable a follow by monotonicity
                if small_full(a, b):
                    continue
                check(product_finite_pass(m, k, l, v, b, a+1),
                      ("subset/product", a, b, m, k, l))
                cases += 1
    return cases


# Complex Gaussian integer arithmetic. A vector is a list of (Re,Im).
Z = (0, 0)
ONE = (1, 0)


def add(u, v):
    return (u[0]+v[0], u[1]+v[1])


def mul(u, v):
    return (u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0])


def abs2(u):
    return u[0]*u[0] + u[1]*u[1]


def dot(u, v):
    h = Z
    for (x, y), z in zip(u, v):
        h = add(h, mul((x, -y), z))
    return h


def vec(dim, coords):
    return [coords.get(i, Z) for i in range(dim)]


def fock(vectors):
    dim = len(vectors[0])
    poly = {(0,)*dim: ONE}
    for row in vectors:
        out = {}
        for idx, val in poly.items():
            for i, z in enumerate(row):
                if z == Z:
                    continue
                t = list(idx)
                t[i] += 1
                key = tuple(t)
                out[key] = add(out.get(key, Z), mul(val, z))
        poly = {key: val for key, val in out.items() if val != Z}
    tot = 0
    for idx, val in poly.items():
        coeff = abs2(val)
        for i in idx:
            coeff *= factorial(i)
        tot += coeff
    return tot


def ratio(q, p):
    return F(fock(q+p), fock(q)*fock(p))


def check_psd(rng):
    # Same-span orthonormal basis rotations, w=1 exactly by equal rho.
    for a in range(1, 9):
        q = [vec(a, {i: ONE}) for i in range(a)]
        p = []
        for i in range(0, a-1, 2):
            p.extend([vec(a, {i: ONE, i+1: (0, 1)}),
                      vec(a, {i: ONE, i+1: (0, -1)})])
        if a % 2:
            p.append(q[-1])
        r = ratio(q, p)
        check(r == 3**(a//2)*2**(a % 2), ("rotated bases", a))
        if a >= 2:
            check(r < 2**a, ("expected obstruction", a))

    # Exact unequal tilts, including zero overlaps.
    for a in range(1, 7):
        for _ in range(6):
            q, p = [], []
            R, w2 = F(1), F(1)
            for i in range(a):
                x = rng.randrange(5)
                y = rng.randrange(1, 6)
                q.append(vec(2*a, {i: ONE}))
                p.append(vec(2*a, {i: (x, 0), a+i: (0, y)}))
                t = F(x*x, x*x+y*y)
                R *= 1+t
                w2 *= t
            check(ratio(q, p) == R and R >= 1+(2**a-1)*w2, ("tilt", a))

    # Random complex PSD stress for the color bound with singleton colors.
    # Even on the ORIGINAL space, normalized by the fine cell products,
    # the product-of-pairs lower bound holds by Fock supermultiplicativity.
    for a in range(1, 6):
        for _ in range(20):
            def randvec():
                v = [(rng.randrange(-2, 3), rng.randrange(-2, 3))
                     for _ in range(3)]
                return v if any(z != Z for z in v) else [ONE, Z, Z]
            q = [randvec() for _ in range(a)]
            p = [randvec() for _ in range(a)]
            base = 1
            cross = 1
            for u, v in zip(q, p):
                base *= dot(u, u)[0]*dot(v, v)[0]
                cross *= abs2(dot(u, v))
            check(fock(q+p) >= base + (2**a-1)*cross,
                  ("random singleton colors", a))

    # Mixed colors: an adversarial size-two rotation times a size-one tilt.
    q = [vec(4, {i: ONE}) for i in range(3)]
    for x in range(5):
        for y in range(1, 5):
            p = [vec(4, {0: ONE, 1: (0, 1)}),
                 vec(4, {0: ONE, 1: (0, -1)}),
                 vec(4, {2: (x, 0), 3: (0, y)})]
            w2 = F(x*x, x*x+y*y)
            check(ratio(q, p) >= 1+(3*2-1)*w2, "mixed colors")


def stress_triangles(rng):
    # No PSD restriction is necessary for this combinatorial inequality.
    for b in (4, 6, 8, 10):
        s = tri_threshold(b)
        for _ in range(10):
            w = [[F(i == j) for j in range(b)] for i in range(b)]
            for i in range(b):
                for j in range(i):
                    w[i][j] = w[j][i] = F(rng.randrange(9), 8)

            @lru_cache(None)
            def perm(mask):
                if not mask:
                    return F(1)
                i = b-mask.bit_count()
                return sum(w[i][j]*perm(mask ^ (1 << j))
                           for j in range(b) if mask >> j & 1)

            @lru_cache(None)
            def matching_avg(mask):
                if not mask:
                    return F(1)
                bit = mask & -mask
                i = bit.bit_length()-1
                rest = mask ^ bit
                return sum((1+s*w[i][j]**2)*matching_avg(rest ^ (1 << j))
                           for j in range(b) if rest >> j & 1)/rest.bit_count()

            mask = (1 << b)-1
            check(perm(mask) <= matching_avg(mask), ("triangle stress", b))


def main():
    expected_old = (1, 2, 3, 4, 7, 11, 19, 32, 57, 77)
    expected_new = (1, 2, 3, 4, 7, 11, 19, 32, 47, 65)
    print("b  old  new(one color)  matching parameter after")
    for b in range(2, 41):
        before = min(old_frame(b), old_match(b))
        sm = min(tri_threshold(b), old_match(b))
        after = full(b)
        if b <= 11:
            check((before, after) == (expected_old[b-2], expected_new[b-2]),
                  ("displayed wreath table", b, before, after))
        print(b, before, after, sm)

    check_order_and_mathieu()
    cases = check_products()
    rng = Random(472024)
    check_psd(rng)
    stress_triangles(rng)
    print("Certified primitive rows (physical cell size, degree cutoff):")
    print(ROWS)
    print("Finite subset/product triples checked beyond shortcuts:", cases)
    print("All checks passed.")


if __name__ == "__main__":
    main()
