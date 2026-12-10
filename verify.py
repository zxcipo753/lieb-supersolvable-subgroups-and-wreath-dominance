#!/usr/bin/env python3
"""Finite certificates for the paper on supersolvable permanental dominance.

Run with Python 3.8 or later. Part I uses integers and fractions throughout.
It checks the finite lemmas and the stated polynomial identities. The
measure, representation, scaling, and induction arguments are in main.tex.
Pass --stress to add the separate floating-point diagnostics in Part II.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt, prod


def check(condition, message):
    """Keep every check active, including under python -O."""
    if not condition:
        raise AssertionError(message)


# Part I: Exact Rational & Finite Combinatorial Certificates

def affine_maps(p):
    for slope in range(1, p):
        for shift in range(p):
            yield tuple((slope * i + shift) % p for i in range(p))


def cycle_type(perm):
    seen = [False] * len(perm)
    lengths = []
    for start in range(len(perm)):
        if seen[start]:
            continue
        i, length = start, 0
        while not seen[i]:
            seen[i] = True
            i, length = perm[i], length + 1
        lengths.append(length)
    return tuple(sorted(lengths))


def matching_number(cycles):
    return sum(length // 2 for length in cycles)


def matchings(edges, size):
    return [edgeset for edgeset in combinations(edges, size)
            if len({v for e in edgeset for v in e}) == 2 * size]


def check_uniform_coverage(edges, choices, context):
    counts = Counter(e for matching in choices for e in matching)
    check(set(counts) == set(edges) and len(set(counts.values())) == 1,
          "Nonuniform edge coverage: " + context)


def matching_certificates():
    """Count incidences of actual labeled edges, before taking upper bounds."""
    expected_weights = {
        5: {F(1): 5, F(7, 5): 10},
        7: {F(1, 3): 21, F(23, 63): 42, F(4, 9): 42},
    }
    seven_types = {
        (1, 2, 2, 2): (3, 1), (1, 6): (9, 2),
        (7,): (14, 7), (1, 3, 3): (9, 0),
    }
    for p in (5, 7):
        edges = list(combinations(range(p), 2))
        all_pairs = matchings(edges, 2)
        check(len(all_pairs) == 3 * comb(p, 4), "K_p two-matchings")
        charges = Counter()
        types = Counter()
        for g in affine_maps(p):
            if g == tuple(range(p)):
                continue
            cycles = cycle_type(g)
            types[cycles] += 1
            moved_edges = sorted({tuple(sorted((i, j))) for i, j in enumerate(g)
                                  if i != j})
            pairs = matchings(moved_edges, 2)
            check_uniform_coverage(moved_edges, pairs, str((p, g)))
            for pair in pairs:
                charges[pair] += F(1, len(pairs))
            if p == 7:
                triples = matchings(moved_edges, 3)
                check((len(pairs), len(triples)) == seven_types[cycles],
                      "Seven-point matching counts per element")
                if triples:
                    check_uniform_coverage(moved_edges, triples, str(g))
                else:
                    check(cycles == (1, 3, 3), "Complementary triangles")
        check(set(charges) == set(all_pairs), "Incomplete matching inventory")
        check(Counter(charges.values()) == expected_weights[p], "Matching coefficients")
        charge = sum(F(count, 2**matching_number(cycles)-1)
                     for cycles, count in types.items())
        expected = F(19, 3) if p == 5 else F(14, 3) + F(27, 7)
        check(charge == expected > 1, "Singleton charge before matching averaging")
        if p == 7:
            check(types == {(1, 2, 2, 2): 7, (1, 6): 14, (7,): 6,
                            (1, 3, 3): 14}, "Seven-point affine cycle types")

        for size in (4, 5):
            sets = [set(vertices) for vertices in combinations(range(p), size)]
            for pair in all_pairs:
                support = set(pair[0] + pair[1])
                check(sum(support <= s for s in sets) == comb(p - 4, size - 4),
                      "Principal-set matching incidence")
            for edge in edges:
                e = set(edge)
                check(sum(e <= s for s in sets) == comb(p - 2, size - 2),
                      "Principal-set edge incidence")
                check(sum(e.isdisjoint(s) for s in sets) ==
                      (comb(p - 2, size) if size <= p - 2 else 0),
                      "Complementary edge incidence")

    weight5 = F(5, 28)
    check((1 - weight5) * F(2, 5) + weight5 * 6 == F(7, 5),
          "Five-point averaging")
    check(F(2, comb(7, 4)) == F(2, 35) and
          F(6 * comb(3, 1), comb(7, 5)) == F(6, 7),
          "Seven-point matching averages")
    check(F(5, 18) * F(comb(5, 4), comb(7, 4)) == F(5, 126) and
          F(1, 2) * F(1, comb(7, 5)) == F(1, 42) and
          F(-2 * comb(5, 3), comb(7, 5)) == F(-20, 21),
          "Complementary-block coefficients")
    check(weight7(1) == F(121, 756) and weight7(8) == F(61, 126),
          "Endpoint weights")
    for t in (1, 8):  # Both sides are affine in t.
        check(F(2, 35) + F(4, 5) * weight7(t) == F(t + 4, 27),
              "Seven-point matching coefficient")
    check(F(1, 42) - F(5, 126) == F(-1, 63) and
          F(5, 108) * F(-1, 63) == F(-5, 6804),
          "Concavity coefficient per unit of s")
    for x in range(4):  # Cubic identity at four distinct rational arguments.
        check(x**3 - 12*x + 16 == (x - 2)**2 * (x + 4), "Affine weight tangent")
    for s, expected in ((F(3, 4), F(19, 16)), (F(3), F(1))):
        check(2*s*(1-F(5, 18)*s) == expected >= 1, "Triangle reciprocal")
    check(F(2, 3) / (1 + F(2, 3)*F(3, 4)) == F(4, 9),
          "Triangle reciprocal on the first interval")


def weight7(t):
    return F(5 * (t + 4), 108) - F(1, 14)


def spectral_minor(n, k, j):
    d = 2 - F(n, k)
    return sum((comb(k, i) * comb(n-k, j-i) * d**i * 2**(j-i)
                for i in range(max(0, j+k-n), min(k, j)+1)), F(0))


def spectral_certificates():
    ratios5 = [F(67, 35), F(1, 30), F(17, 210), F(411, 4480)]
    ratios7 = {
        1: [F(6383, 6804), F(7327, 34020), F(1033, 6804),
            F(29821, 217728), F(558659, 4252500), F(2249, 17496)],
        8: [F(761, 567), F(286, 2835), F(25, 378), F(365, 5184),
            F(26072, 354375), F(380, 5103)],
    }
    total = zeros = 0
    for n in (5, 7):
        for k in range(1, n + 1):
            eigenvalues = [F(n, k)] * k + [F(0)] * (n-k)
            s = F(n * (n-k), 2*k)
            check(s == comb(n, 2) - sum(a*b for a, b in combinations(eigenvalues, 2)),
                  "Trace-simplex edge sum")
            d = [2 - x for x in eigenvalues]
            for j in (4, 5):
                check(spectral_minor(n, k, j) == sum(prod(row) for row in combinations(d, j)),
                      "Elementary symmetric coefficient")
            e4, e5 = spectral_minor(n, k, 4), spectral_minor(n, k, 5)
            if n == 5:
                h = (23*(1-e4/5) + 5*(1-e5-2*s))/28
                entries = [(h, ratios5)]
            else:
                entries = []
                for t in (1, 8):
                    w = weight7(t)
                    l4 = 1-e4/35 + F(5*t, 126)*s
                    l5 = 1-e5/21 + (F(t, 42)-F(20, 21))*s
                    entries.append(((1-w)*l4+w*l5, ratios7[t]))
            for h, table in entries:
                check(h >= s/100, "Spectral gap at " + str((n, k)))
                if s:
                    check(h/s == table[k-1], "Printed spectral ratio")
                else:
                    check(h == 0, "Identity spectrum")
                    zeros += 1
                total += 1
    check((total, zeros) == (19, 3), "Spectral comparison count")


def cubic_certificates():
    # Each expression in the determinant is of degree <= 2 in every variable.
    for x, y, z, r in product(range(3), repeat=4):
        s, pairs = x+y+z, x*y+x*z+y*z
        determinant = (s+3*r)**2 - 3*(x*y*z-r*r) - (s*s-3*pairs)
        check(determinant == 3*(pairs-x*y*z+2*s*r+4*r*r),
              "Hermitian S3 determinant, including imaginary part")
        check(pairs-x*y*z-2*s*r+4*r*r == (x-2*r)*(y+z-2*r)+(1-x)*y*z,
              "Negative real part factorization")
    # Equation (6): lambda/h=(h+2)/72 when h(h+2)=72 lambda.
    for h in (F(1), F(2), F(4)):
        lam = h*(h+2)/72
        check(1+72*lam == (h+1)**2 and lam/h == (h+2)/72,
              "Square-root rationalization")
    # Cauchy--Schwarz gives sum sqrt(1+72 lambda) <= sqrt(r(r+72)).
    for rank in (1, 2, 3):
        check((18-rank)**2-rank*(rank+72) == 108*(3-rank) >= 0,
              "Equation (6), rank bound")
    check(F(3*(5+1), 72) == F(1, 4) and 5**2 == 1+72//3,
          "Equation (6), concavity endpoint")
    check(6*12 == 72 and F(1, 4)*12 == 3, "Six-factor arithmetic mean")
    # A 3 by 3 by 3 grid proves the identity of multidegree (2,2,2).
    for x, y, z in product(map(F, range(3)), repeat=3):
        split = F(3, 4)*(1+3*x*x) + F(1, 4)*(1+4*y*y)*(1+4*z*z)
        row = 1+x*x+y*y+z*z+2*x*y*z
        check(split-row == (2*y*z-x/2)**2+x*x, "Equation (8), square completion")
    check(factorial(3)**4 == 1296, "Degree-nine group order")


def medium_affine_certificates():
    for p, count in ((11, 109), (13, 155), (17, 271), (19, 341)):
        triples = Counter()
        group = list(affine_maps(p))
        check(len(set(group)) == count+1, "Affine group order")
        for g in group:
            if g == tuple(range(p)):
                continue
            cycles = cycle_type(g)
            moved = p - cycles.count(1)
            check(moved >= 10 and matching_number(cycles) >= 4 and
                  len({l for l in cycles if l > 1}) == 1, "Affine cycle bound")
            inverse = [0]*p
            for i, j in enumerate(g):
                inverse[j] = i
            triples.update((i, inverse[i], j) for i, j in enumerate(g) if i != j)
        check(len(triples) == p*(p-1)**2 and set(triples.values()) == {1},
              "Two-point determination, including a repeated neighbor")
        check(F(p-1, 4) >= F(5, 2) and F(p, p-1) <= F(11, 10),
              "Common affine row parameters")
    # Numerator of d[u^5/((1+u)^4-1)]/du after removal of u^4.
    check(all((5-j)*comb(4, j) > 0 for j in range(1, 5)), "Equation (13), monotonicity")
    check(F(4, 3)**4 > 3 and F(341, 3**5) == F(341, 243) < 2,
          "Equation (13), small-permanent endpoint")
    tail = F(1, 32) + F(2, 3)*F(1, 8)
    check(tail == F(11, 96), "Integral tail from four")
    check(F(1, 2)**5 < F(3, 16)**2, "Bound for the transition entry at three")
    b3 = 1 + F(3, 16) + tail
    check(b3 == F(125, 96) and b3**2 < F(20, 11), "Equation (14), B(3)")
    for s in range(2, 19):
        check((s+tail)**2 < F(10, 11)*(factorial(s+1)-1),
              "Equation (14), factorial endpoint " + str(s))
        check((s+1+tail)**2 <= F(9, 4)*(s+tail)**2 and
              factorial(s+2)-1 >= 4*(factorial(s+1)-1), "Endpoint growth")


def prime_and_solvable_certificates():
    for p, lower in ((23, 10), (29, 10), (31, 10)):
        counts = Counter(matching_number(cycle_type(g)) for g in affine_maps(p)
                         if g != tuple(range(p)))
        check(min(counts) >= lower and 2**lower >= p*(p-1), "Prime affine threshold")
        check(sum(F(count, 2**m-1) for m, count in counts.items()) <= 1, "Prime T_2")
        if p == 23:
            check(min(counts) == 10, "Order-eleven multiplier")
    # log(2) >= 1/2 by integrating 1/x on [1,2].
    check(F(1, 6) > F(1, 31)+F(1, 30), "Increasing large-prime ratio")

    by_exponent = defaultdict(list)
    for p in range(2, 512):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        b, d = p, 1
        while b < 512:
            m = (b+3)//4 if p == 2 else (b-b//p+2)//3
            a = (512+b-1)//b
            check((a-1)*b < 512 <= a*b, "Least cell size")
            ratio = F((a+1)**m, b**(d+1))
            check(ratio >= 1, "Solvable top at " + str((p, d, a)))
            by_exponent[d].append((ratio, b, a, m))
            b, d = b*p, d+1
    check([len(by_exponent[d]) for d in range(1, 9)] == [97, 8, 4, 2, 2, 1, 1, 1]
          and sum(map(len, by_exponent.values())) == 116, "All prime powers below 512")
    minima = [min(by_exponent[d]) for d in range(1, 9)]
    check([row[1:] for row in minima] == [(3,171,1), (4,128,1), (8,64,2), (16,32,4),
                                          (32,16,8), (64,8,16), (128,4,32), (256,2,64)],
          "Affine degree table")
    check(min(minima)[0] == F(4225, 4096), "Smallest affine slack")
    check(F(2*512, 9) > 9*10 and 2**(512//4) >= 512**10 and
          F(1, 2) > F(1, 9)+F(1, 10), "Binary threshold and increasing ratio")


def primitive_top_certificates():
    b = 2**24
    root, x = isqrt(b), 24
    check(root**2 == b, "Square root of threshold")
    check(1+x*(1+x)-F(root-1, 6) == F(-163, 2), "Small-order charge at threshold")
    check(F(1, 4) > F(2, x), "Exponential-to-quadratic logarithmic slope")
    max_letters = 3*root
    check(F(root, 18) >= F(x, 2)+4 and 2**(x//2+2) >= max_letters,
          "Product-action logarithmic bound")
    check(2**(b//(6*max_letters)) >= 4*max_letters, "Geometric ratio at worst support")
    check(F(1, 4) > F(1, x+8) and F(4, 3)**2 < 2, "Growth and coordinate counts")
    q = F(1, 4)
    check(2*q*q/(1-q) == F(1, 6) and 2*q*q + F(1, 6) < 1,
          "Combined product-action charges")


def wreath_certificates():
    # Recurrence distinguished by the cycle containing the first point.
    counts = [[1]]
    for b in range(1, 9):
        row = [0] * (b//2+1)
        for length in range(1, b+1):
            choices = comb(b-1, length-1) * factorial(length-1)
            for previous, count in enumerate(counts[b-length]):
                row[previous+length//2] += choices*count
        counts.append(row)
        if b == 1:
            continue
        direct = Counter(matching_number(cycle_type(g)) for g in permutations(range(b)))
        check([direct[k] for k in range(len(row))] == row, "Cycle counts at b=" + str(b))
        m = b//2
        c = b if b % 2 else b-1
        wall = F(c*(2*b-1), 3)
        check(row[1] == comb(b, 2)+2*comb(b, 3) == m*wall, "Sharp first coefficient")
        for k in range(1, m+1):
            exact_pairs = factorial(b)//(2**k * factorial(k) * factorial(b-2*k))
            check(exact_pairs == comb(m, k)*prod(c-2*j for j in range(k)),
                  "Labeled matchings")
            finer_bound = comb(m, k)*F(c*(2*b-k), 3)**k
            check(row[k] <= finer_bound <= comb(m, k)*wall**k, "Quadratic wall")
    for b, a, expected in ((4, 3, 7), (5, 4, 15), (6, 5, F(55, 3))):
        c = b if b % 2 else b-1
        check(2**a-1 >= F(c*(2*b-1), 3) == expected, "Named wreath example")
    e_bound = F(11, 4)
    check(sum(F(1, factorial(j)) for j in range(4)) + F(5, 96) < e_bound,
          "Exponential-series upper bound")
    check(F(factorial(15), 2**7*factorial(7)) == 2027025 > e_bound**14,
          "Rank-two factorial threshold")
    check(2*7+3 > e_bound**2 and F(2*7+2, 3) > e_bound,
          "Rank-two growth factors")
    # Cleared polynomial in the final small-s branch of the three-quadratic proof.
    for s, h in product(map(F, range(4)), repeat=2):
        cleared = (1+s*h)*(1+2*s*s*h*h-2*s*(1+h))+s*s*(1+h)**2
        check(cleared == (1-s)**2-s*h+s*s*h*h+2*s**3*h**3,
              "Three-quadratic polynomial identity")


def polynomial_sum(polynomials):
    result = Counter()
    for polynomial in polynomials:
        result.update(polynomial)
    return {m: c for m, c in result.items() if c}


def polynomial_product(left, right):
    result = Counter()
    for (i, j), a in left.items():
        for (k, l), b in right.items():
            result[i+k, j+l] += a*b
    return {m: c for m, c in result.items() if c}


def real_fock_pair(left, right):
    """Exact real-coefficient inner product in two variables, used only in Part I."""
    return sum(c * right.get((i, j), 0) * factorial(i) * factorial(j)
               for (i, j), c in left.items())


def monomial(matrix, perm):
    return prod(matrix[i][j] for i, j in enumerate(perm))


def permanent(matrix):
    """Leibniz sum; the number type is inherited from the matrix entries."""
    return sum(monomial(matrix, g) for g in permutations(range(len(matrix))))


def obstruction_certificates():
    p = [{(2, 0): 1, (1, 1): 1}, {(0, 2): 1, (1, 1): 1}, {(1, 1): -1}]
    e1 = polynomial_sum(p)
    e2 = polynomial_sum(polynomial_product(x, y) for x, y in combinations(p, 2))
    e3 = polynomial_product(polynomial_product(p[0], p[1]), p[2])
    n1, n3 = real_fock_pair(e1, e1), real_fock_pair(e3, e3)
    check(e2 == {} and (n1, n3) == (5, 240), "Fock elementary symmetric norms")
    gram = [[real_fock_pair(x, y) for y in p] for x in p]
    check(gram == [[3, 1, -1], [1, 3, -1], [-1, -1, 1]], "Quadratic Gram")

    def gram_permanent(z):
        return permanent([[1 + z*g for g in row] for row in gram])

    for z in range(4):  # Equality of cubics in z=t^2.
        check(gram_permanent(z) == 6+10*z+6*z*z+18*z**3, "Linear-model permanent")
    n, t = 10**6, F(1, 10)
    one = [factorial(2*j)//(2**j) for j in (1, 2, 3)]
    check(one == [1, 6, 90], "Squared Fock norms of one centered summand")
    moment4 = F(n*one[1] + 4*comb(n, 2), n**2)
    moment6 = F(n*one[2] + 9*one[1]*n*(n-1) + 36*comb(n, 3), n**3)
    check(moment4 == 2+F(4, n) and moment6 == 6+F(36, n)+F(48, n*n),
          "Multinomial moments of Z")
    gap = gram_permanent(t*t) - (moment6+n1*t*t*moment4+n3*t**6)
    formula = 6*t**4-222*t**6-(36+20*t*t)/n-F(48, n*n)
    check(gap == formula == F(21362497, 62500000000) > 0,
          "Super-Wick counterexample")

    # Evaluate the general construction directly at several degrees.
    # The uniform-in-a bound and the choices of t and N are proved in the paper.
    for degree in range(2, 9):
        lifted = [{(i + degree - 2, j): c for (i, j), c in q.items()} for q in p]
        a, b, c = factorial(degree), factorial(degree-1), 2*factorial(degree-2)
        e, j2 = a+b+c, a*c+2*b*b
        d = sum(w*factorial(3*degree-k) for k, w in ((2, 2), (3, 24), (4, 24)))
        terms = polynomial_product(polynomial_product(lifted[0], lifted[1]), lifted[2])
        check(polynomial_sum(polynomial_product(x, y) for x, y in combinations(lifted, 2))
              == {} and real_fock_pair(terms, terms) == d, "Lifted product coefficients")
        mu2 = factorial(2*degree)//a**2
        mu3 = factorial(3*degree)//a**3
        t = F(j2, 2*(j2+d+1))
        threshold = F(2*((9+e)*mu2+mu3), j2) / t**4
        n = 1 + (threshold.numerator + threshold.denominator - 1)//threshold.denominator
        moment4 = F(n*mu2 + 4*comb(n, 2), n*n)
        moment6 = F(n*mu3 + 9*mu2*n*(n-1) + 36*comb(n, 3), n**3)
        lifted_gram = [[1 + t*t*real_fock_pair(x, y) for y in lifted] for x in lifted]
        lower = j2*t**4 - d*t**6 - F((9+e)*mu2+mu3, n)
        check(permanent(lifted_gram) - (moment6+e*t*t*moment4+d*t**6) >= lower > 0,
              "Explicit higher-degree parameters at a=" + str(degree))

    # For distinct tetrahedral nonpolar vectors, |1+2 omega|^2 = 1+4-2.
    check(F(1+4-2, 9) == F(1, 3), "Tetrahedral squared edge modulus")
    sizes = Counter()
    for g in permutations(range(4)):
        cycles = cycle_type(g)
        if (4-len(cycles)) % 2 == 0:
            sizes[cycles] += 1
    check(sizes == {(1,1,1,1): 1, (2,2): 3, (1,3): 8}, "Even tetrahedral classes")
    p4 = F(factorial(4)+8*factorial(1)*factorial(3), 27)
    rational_part = 1+F(sizes[2,2], 9)
    triangle_part_squared = F(sizes[1,3]**2, 27)
    check(p4 == F(8, 3) and rational_part == F(4, 3) and p4 > rational_part and
          (p4-rational_part)**2 < triangle_part_squared, "Strict tetrahedral gap")


# Part II: Optional Pure-Stdlib Complex Matrix Diagnostics

def complex_diagnostics():
    """Deterministic floating-point examples; none is a proof over the PSD cone."""
    import random
    from math import sqrt

    def inner(left, right):
        return sum(z.conjugate()*w for z, w in zip(left, right))

    def gram(vectors):
        return [[inner(v, w) for w in vectors] for v in vectors]

    def close(a, b):
        return abs(a-b) <= 1e-10*max(1.0, abs(a), abs(b))

    def normalize(v):
        length = sqrt(inner(v, v).real)
        return [z/length for z in v]

    rng = random.Random(314159)
    for p in (5, 7):
        frames = [[normalize([complex(rng.uniform(-1, 1), rng.uniform(-1, 1))
                              for _ in range(rank)]) for _ in range(p)]
                  for rank in (2, 3)]
        frames.append([[complex(i == j) for j in range(p)] for i in range(p)])
        for frame in frames:
            a = gram(frame)
            value = permanent(a)
            absolute = sum(abs(monomial(a, g)) for g in affine_maps(p))
            edges = sum(abs(a[i][j])**2 for i, j in combinations(range(p), 2))
            check(close(value.imag, 0) and
                  value.real-absolute >= edges/100 - 1e-9*max(1.0, abs(value)),
                  "Sampled affine gap")

    # A nonreal triangle distinguishes the orbit Gram from the left regular matrix.
    a = gram([[1+0j, 0j], [1+0j, 1+0j], [1+0j, 1j]])
    perms = list(permutations(range(3)))
    check(abs(monomial(a, (1, 2, 0)).imag) > 0.5, "Genuinely nonreal test")
    for h, k in product(perms, repeat=2):
        kh_inv = tuple(k[h.index(i)] for i in range(3))
        hk_inv = tuple(h[k.index(i)] for i in range(3))
        entry = prod(a[h[i]][k[i]] for i in range(3))
        check(close(entry, monomial(a, kh_inv)) and
              close(entry.conjugate(), monomial(a, hk_inv)), "Orbit Gram transpose")

    # Compare direct wreath entries with products of cross-Gram entries.
    cells = [[normalize([complex(rng.random(), rng.random()) for _ in range(3)])
              for _ in range(3)] for _ in range(3)]
    full = gram([v for cell in cells for v in cell])
    cross = {}
    for i, j, alpha, beta in product(range(3), range(3), perms, perms):
        cross[i, j, alpha, beta] = prod(inner(cells[i][alpha[m]], cells[j][beta[m]])
                                        for m in range(3))
    for tau, pi in product(perms, repeat=2):
        alpha, beta = rng.choices(perms, k=3), rng.choices(perms, k=3)
        h = [3*tau[i]+alpha[i][m] for i in range(3) for m in range(3)]
        k = [3*pi[i]+beta[i][m] for i in range(3) for m in range(3)]
        entry = prod(full[x][y] for x, y in zip(h, k))
        check(close(entry, prod(cross[tau[i], pi[i], alpha[i], beta[i]]
                                for i in range(3))), "Source-cell Kronecker block")

    c, d = gram(cells[0]), gram(cells[1])
    frame = []
    for u, v in zip(cells[0], cells[1]):
        frame.extend([u + [0j]*3, [0j]*3 + v])
    full = gram(frame)
    block = [[permanent([row[2*j:2*j+2] for row in full[2*i:2*i+2]])
              for j in range(3)] for i in range(3)]
    hadamard = [[x*y for x, y in zip(row, other)] for row, other in zip(c, d)]
    check(close(permanent(full), permanent(c)*permanent(d)) and
          close(permanent(block), permanent(hadamard)), "Chollet specialization")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stress", action="store_true",
                        help="also run deterministic complex floating-point diagnostics")
    args = parser.parse_args()
    print("Part I: Exact Rational & Finite Combinatorial Certificates")
    cases = [
        (matching_certificates, "15 and 105 matching weights, uniform coverage, averaging and concavity"),
        (spectral_certificates, "19 trace-simplex comparisons and the printed fractions"),
        (cubic_certificates, "S3 Hermitian determinant and cubic scaling identities (6), (8)"),
        (medium_affine_certificates, "four affine row bounds (13), (14), factorial endpoints 2 through 18"),
        (prime_and_solvable_certificates, "prime tests 23, 29, 31 and 116 prime powers below 512, plus 512"),
        (primitive_top_certificates, "both primitive-group alternatives at 2^24"),
        (wreath_certificates, "all matching counts for b = 2 through 8 and the rank-two threshold"),
        (obstruction_certificates, "exact polynomial and tetrahedral counterexamples"),
    ]
    for certificate, label in cases:
        certificate()
        print("  PASS  " + label)
    if args.stress:
        print("Part II: Optional Pure-Stdlib Complex Matrix Diagnostics (floating-point sanity tests)")
        complex_diagnostics()
        print("  PASS  affine samples, orbit transpose, source-cell blocks, and orthogonal factors")


if __name__ == "__main__":
    main()

