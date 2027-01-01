#!/usr/bin/env python3
"""Finite, exact checks for the polynomial reduction and dimension estimates.

Run with python3 -I -B -W error verify.py. Standard library only.
The reduction is in §§1–3, allocation and selection in §§4 and 16,
and the applications in §17. The tests refer to the local proofs.
The antecedent affine argument is cited as Peng–Wu, 10.5281/zenodo.25818633.
"""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, factorial, gcd
from pathlib import Path
import re
from random import Random


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mv(a, x):
    return tuple(dot(r, x) for r in a)


def mm(a, b):
    cols = transpose(b)
    return tuple(tuple(dot(r, c) for c in cols) for r in a)


def chain(*args):
    value = args[0]
    for a in args[1:]:
        value = mm(value, a)
    return value


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def power(a, n):
    result = eye(len(a))
    for _ in range(n):
        result = mm(result, a)
    return result


def inverse(a):
    n = len(a)
    rows = [list(map(F, x+y)) for x, y in zip(a, eye(n))]
    for i in range(n):
        pivot = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v/rows[i][i] for v in rows[i]]
        for k in range(n):
            if i != k and rows[k][i]:
                rows[k] = [v-rows[k][i]*u for v, u in zip(rows[k], rows[i])]
    require(tuple(tuple(r[:n]) for r in rows) == eye(n), "elimination")
    return tuple(tuple(r[n:]) for r in rows)


def reduce_mod(v, q):
    return tuple(x % q for x in v)


def binary_rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)


def binary_action(a, v):
    return ((a[0] if v & 1 else 0) ^ (a[1] if v & 2 else 0)
            ^ (a[2] if v & 4 else 0))


def binary_compose(a, b):
    return tuple(binary_action(a, x) for x in b)


def top_degree_check():
    """Commuting pairs and the invariants of V and V tensor its dual."""
    gl = [a for a in product(range(8), repeat=3) if binary_rank(a) == 3]
    require(len(gl) == 168, "GL(3,2)")
    identity = (1, 2, 4)
    maps = list(product(range(8), repeat=3))
    central = {a: {t for t in maps if binary_compose(a, t) == binary_compose(t, a)}
               for a in gl}
    pairs = lost = 0
    smallest = 9
    for a, b in product(gl, repeat=2):
        if b not in central[a]:
            continue
        pairs += 1
        lost += not any(binary_action(a, x) == x == binary_action(b, x)
                        for x in range(1, 8))
        fixed = central[a] & central[b]
        require(identity in fixed, "identity endomorphism")
        dim = len(fixed).bit_length()-1
        require(2**dim == len(fixed), "invariant subspace cardinality")
        smallest = min(dim, smallest)
    require((pairs, lost, smallest) == (1008, 384, 3), "local coefficient control")
    print(f"PASS  {pairs} commuting pairs, {lost} lose all fixed vectors, "
          f"minimum fixed endomorphism dimension {smallest}")


def cyclic_test():
    # Each equation cuts out c*q**(rank-1) vectors.
    families = [
        ((1, 0), (0, 1), (1, 1)),
        ((2,), (-2,), (4,)),
        ((4, -8), (0, -6), (3, 3), (-3, 8), (-16, 16)),
        ((6, 0, 3), (-4, 8, 0), (0, -2, 4), (8, 4, 0)),
        ((-10, 0), (0, 14), (-6, 2), (8, -16), (2, -4), (0, 0))
    ]
    total = 0
    for weights in families:
        rank = len(weights[0])
        weights = tuple(w for w in weights if any(w))
        divisor = [reduce(gcd, w, 0) for w in weights]
        c = [v & -v for v in divisor]
        q = 1 << sum(c).bit_length()
        require(q//2 <= sum(c) < q, "strict dyadic cutoff")
        trials = set(product(range(q), repeat=rank))
        total += len(trials)
        bad = set()
        for w, count in zip(weights, c):
            kernel = {v for v in trials if dot(w, v) % q == 0}
            require(len(kernel) == count*q**(rank-1), "cyclic kernel formula")
            bad |= kernel
        require(len(trials-bad) >= (q-sum(c))*q**(rank-1) > 0, "union bound")
        v = min(trials-bad)
        require(all(dot(v, w) % q for w in weights), "one joint witness")
    require(all(any(dot(w, v) % 2 == 0 for w in families[0])
                for v in product(range(2), repeat=2)), "rank-two involution failure")

    # Over F_17, unflatten a diagonal action with weights (2,-2)
    # by (x,y) -> (x,y+x^2). On the graph the extra weight is 4.
    def shear(t, x, z):
        a, b = pow(t, 2, 17), pow(t, -2, 17)
        return reduce_mod((a*x, b*(z-x*x) + (a*x)**2), 17)

    plane = list(product(range(17), repeat=2))
    counts = []
    for order in (2, 4, 8, 16):
        t = pow(3, 16//order, 17)
        require(pow(t, order//2, 17) == 16, "exact torsion order")
        counts.append(sum(shear(t, *v) == v for v in plane))
        for v in plane:
            require(shear(pow(t, -1, 17), *shear(t, *v)) == v, "inverse shear")
    require(counts == [289, 1, 1, 1], "even weights in a shear")
    require(total == 6176, "dyadic residue total")
    print(f"PASS  simultaneous cyclic detection on {total} residues, "
          f"even-weight fixed counts {counts}")


def conjugation_check():
    # F_49 = F_7[i], i^2 = -1. The norm-one element t=2+2i
    # satisfies t^2=i and conjugation sends t to t^-1.
    def mul(z, w):
        a, b = z
        c, d = w
        return ((a*c-b*d) % 7, (a*d+b*c) % 7)

    def bar(z):
        return (z[0], -z[1] % 7)

    t = (2, 2)
    roots = [(1, 0)]
    for _ in range(7):
        roots.append(mul(roots[-1], t))
    require(len(set(roots)) == 8 and roots[2] == (0, 1), "quadratic field")
    require(all(bar(u) == roots[-j % 8] for j, u in enumerate(roots)),
            "conjugation on torsion")
    points = set(product(range(7), repeat=2))
    orbits = []
    while points:
        z = min(points)
        orb = {mul(u, w) for u in roots for w in (z, bar(z))}
        require(orb <= points and len(orb) in (1, 2, 4, 8, 16), "dihedral orbit")
        orbits.append(orb)
        points -= orb
    require([o for o in orbits if len(o) == 1] == [{(0, 0)}], "real common point")
    require(sorted(map(len, orbits)) == [1] + [8]*6, "orbit sizes")
    print("PASS  conjugation and the cyclic group on F_49, orbit sizes",
          sorted(map(len, orbits)))


def graph_check():
    # Conjugate the plane translation group by (x,y) -> (x,y+x^3).
    # The coordinates 1,x,x^2,z form an invariant evaluation space.
    q = 7
    plane = list(product(range(q), repeat=2))

    def e(x, z):
        return (1, x, x*x % q, z)

    def mat(a, b):
        return ((1, 0, 0, 0), (a, 1, 0, 0), (a*a, 2*a, 1, 0),
                (b+a**3, 3*a*a, 3*a, 1))

    def act(a, b, x, z):
        return reduce_mod((x+a, z+b+(x+a)**3-x**3), q)

    orbit = set()
    for a, b in plane:
        first = mat(a, b)
        orbit.add(act(a, b, 0, 0))
        for x, z in plane:
            require(reduce_mod(mv(first, e(x, z)), q) == e(*act(a, b, x, z)),
                    "equivariance of the cubic example")
            delta = mm(first, mat(x, z))
            target = mat(a+x, b+z)
            require(all(reduce_mod(s, q) == reduce_mod(t, q)
                        for s, t in zip(delta, target)), "graph representation law")
    require(orbit == set(plane), "orbit of zero")
    require({v for v in plane if reduce_mod((3*v[0], 27*v[1]), q) == v}
            == {(0, 0)}, "split element on the graded plane")
    require(len(plane)**2 == 2401, "graph pairs")
    print("PASS  cubic evaluation graph and all 2401 translation products over F_7")


def heisenberg_check():
    # B = {(0,t,0)}, coordinates on gB are (a,c-ab).
    def law(g, h):
        a, b, c = g
        x, y, z = h
        return (a+x, b+y, c+z+a*y)

    def coset(g):
        a, b, c = g
        return (a, c-a*b)

    def act(g, point):
        a, b, c = g
        x, z = point
        return (a+x, z+c-a*b-b*x)

    grid = list(product(range(-2, 3), repeat=3))
    for g, h in product(grid, repeat=2):
        require(coset(law(g, h)) == act(g, coset(h)), "action on nonnormal cosets")
        require(coset(law(h, (0, g[1], 0))) == coset(h), "right stabilizer")
    require(act((0, 3, 0), (0, 1)) == (0, 1)
            and act((0, 3, 0), (2, 1)) == (2, -5), "label obstruction")
    # Strictly positive irrational returns (3-2 sqrt(2))^j for 1 <= j <= 30.
    a, b = 1, 0
    for _ in range(30):
        a, b = 3*a+4*b, 2*a+3*b
        require(a*a-2*b*b == 1 and b > 0 and 2*b*b > (a-1)**2,
                "irrational projection")
    require(len(grid)**2 == 15625, "coset pairs")
    print("PASS  15625 nonnormal coset products and 30 exact irrational returns")


def clifford_check():
    """Scalar, commutator and degree-four parts using ordered monomials."""
    rng = Random(33402)
    total = 0
    for m in range(2, 11):
        pairs = list(combinations(range(m), 2))

        def skew():
            a = [[0]*m for _ in range(m)]
            for i, j in pairs:
                a[i][j] = rng.randrange(-4, 5)
                a[j][i] = -a[i][j]
            return a

        for _ in range(20):
            y, x = skew(), skew()
            p, q = mm(y, x), mm(x, y)
            coeff = {}
            for (i, j), (k, l) in product(pairs, repeat=2):
                # Each inversion or square of a generator contributes -1.
                neg = (i >= k) + (i >= l) + (j >= k) + (j >= l)
                word = (1 << i) ^ (1 << j) ^ (1 << k) ^ (1 << l)
                coeff[word] = coeff.get(word, 0)+(-1)**neg*y[i][j]*x[k][l]
            b = sum(y[i][j]*x[i][j] for i, j in pairs)
            require(coeff[0] == -b, "Clifford scalar")
            for i, j in pairs:
                require(coeff.get((1 << i) + (1 << j), 0) == q[i][j]-p[i][j],
                        "Clifford commutator sign")
            wedge2 = sum(v*v for word, v in coeff.items() if bin(word).count("1") == 4)
            norm_x = sum(x[i][j]**2 for i, j in pairs)
            norm_y = sum(y[i][j]**2 for i, j in pairs)
            require(wedge2 == norm_x*norm_y+b*b-sum(dot(r, r) for r in p),
                    "wedge with the negative squared-norm term")
            total += 1
    # At rho = 1 the trace estimate can be an equality.
    endpoint = F(1, 2)
    require(endpoint + (1-endpoint)**2/(2-endpoint) == F(2, 3), "weak endpoint")
    for m in range(1, 301):
        a = F(1, 2) + F(1, 6*m)
        rho = 2*a
        require(rho == 1 + F(1, 3*m), "complex threshold")
        require(3*rho**2-2*rho-1 == (rho-1)*(3*rho+1) > 0, "strict Clifford gap")
        kappa = 1/(1+rho)
        require((1+rho)*m-rho**2/(1+2*rho) < 2*m, "strict integer saving")
        require(kappa+(1-kappa)**2/(2-kappa) == 1/(2-kappa) < F(2, 3),
                "scalar trace threshold")
    require(total == 180, "Clifford sample size")
    print(f"PASS  {total} Clifford products and 300 rational threshold tests")


def minor_check():
    # Two rank-two arrays (a sum of two separable products each).
    # §9.1, Lemma 9.1. Each array is tested separately (p = 1).
    n, k, z = 8, 27, 3  # rank bound 2, z^2 = K/3
    require(k >= (2+1)**2 and z*z*(2+1) == k, "minor parameters")
    vertices = tuple(range(n))
    small, corner = 0, 0
    for clip in (0, 1):
        # Factor 3 + (-1)^i (-1)^j makes both ranks at most two.
        m = tuple(tuple((3+(-1)**(i+j))*32**(n-i+min(j, n-1-clip))
                        for j in vertices) for i in vertices)

        def max_entry(indices):
            return max(m[i][j] for i, j in product(indices, repeat=2))

        def delta(indices):
            d = max_entry(indices)
            for i, j in combinations(indices, 2):
                for r, s in combinations(indices, 2):
                    d = max(d, abs(m[i][r]*m[j][s] - m[i][s]*m[j][r]))
            return max(1, d)

        for length in range(2, n+1):
            for indices in combinations(vertices, length):
                u = max_entry(indices)
                rows = {j: [i for i in indices if m[j][i] > k*m[i][j]]
                        for j in indices}
                require(sum(map(len, rows.values())) == comb(length, 2),
                        "precisely one failure per unordered pair")
                big = [j for j in indices if len(rows[j])*8 >= length]
                require(len(big)*8 >= length, "large-column count")
                if z*max_entry(big) <= u:
                    restricted = big
                    small += 1
                else:
                    i, j = max(product(big, repeat=2), key=lambda ij: m[ij[0]][ij[1]])
                    restricted = rows[j]
                    require(i not in restricted and j not in restricted, "border indices")
                    require(z*delta(restricted) < delta(indices), "minor decreases")
                    corner += 1
                require(8*len(restricted) >= length, "restriction size")
                require(z*max_entry(restricted)*delta(restricted) <= u*delta(indices),
                        "potential decreases")
    require((small, corner) == (430, 64), "both restriction counts")
    print(f"PASS  rank-two restrictions, {small} by entry and {corner} by minor")


def filtered_product_check():
    # §13.3, Lemma 13.2. Scalars on 1 through 5 graded pieces. We allow
    # diagonal expansion on some individual steps even when lambda < 1.
    rng = Random(1102)
    checked = 0
    for size, lam in product(range(1, 6), (F(1, 2), F(3, 2))):
        # At t = 0 there is one empty path for each of the h+1 grades.
        require(sum(map(sum, eye(size))) <= comb(0, 0)*comb(size, 1)*4, "empty interval")
        scales = [[rng.randrange(1, 5) for _ in range(size)] for _ in range(14)]
        steps = []
        for left, right in zip(scales, scales[1:]):
            steps.append(tuple(tuple(lam*F(right[i], left[i]) if i == j
                                     else rng.randrange(-2, 3) if i > j else 0
                                     for j in range(size)) for i in range(size)))
        for start in range(len(steps)):
            mat = eye(size)
            for stop in range(start+1, len(steps)+1):
                mat = mm(steps[stop-1], mat)
                t = stop-start
                require(all(mat[i][i] == lam**t*F(scales[stop][i], scales[start][i])
                            for i in range(size)), "interval telescoping")
                bound = sum(comb(t, j)*comb(size, j+1)*2**j * 4**(j+1) * lam**(t-j)
                            for j in range(min(t, size-1)+1))
                require(sum(abs(x) for row in mat for x in row) <= bound,
                        "filtered-product bound")
                checked += 1
    require(checked == 910, "filtered intervals")
    print(f"PASS  {checked} exact filtered intervals")


def junction_check():
    """§14.4, (14.12), (14.14)–(14.16). The common T-entry need not commute with d."""
    def affine(a, b, c, e, x=0, y=0):
        return ((a, b, x), (c, e, y), (0, 0, 1))

    def translation(x, y):
        return affine(1, 0, 0, 1, x, y)

    def scalar(a):
        return affine(a, 0, 0, a)

    d = affine(F(3, 2), 0, 0, F(2, 3))
    h = affine(1, 1, 0, 1)
    require(mm(d, h) != mm(h, d), "noncommuting auxiliary coordinate")
    p = [mm(scalar(1+F(1, 2**j)), h) for j in range(9)]
    obs = [mm(translation(F(2, 2**j), F(-3, 2**j)), x)
           for j, x in enumerate(p)]
    q = [eye(3)]
    words = [eye(3)]
    remainders = [inverse(p[0])]
    noncentral_errors = 0
    for j in range(8):
        # o_j in GL_2^+, with a bounded preliminary correction.
        bar = affine(1, 0, F((-1)**j, 8), 1)
        ordinary = chain(bar, d, inverse(remainders[j]))
        shift = translation(2*j-1, j+1)
        q.append(mm(ordinary, q[-1]))
        words.append(chain(shift, ordinary, words[-1]))
        r_new = chain(q[-1], inverse(p[j+1]), inverse(power(d, j+1)))
        Q = mm(p[j], inverse(p[j+1]))
        require(mm(Q, d) == mm(d, Q), "auxiliary coordinate cancels")
        require(r_new == mm(bar, Q), "remainder update")
        remainders.append(r_new)
        for i in range(j+2):
            ratio = chain(r_new, p[j+1], inverse(p[i]), power(d, j+1-i),
                          inverse(remainders[i]))
            require(ratio == mm(q[j+1], inverse(q[i])), "ordinary interval formula")
        prev = chain(inverse(remainders[j]), words[j], inverse(obs[j]))
        nxt = chain(inverse(r_new), words[j+1], inverse(obs[j+1]))
        v = chain(inverse(bar), words[-1], inverse(obs[j]))
        require(v == chain(inverse(bar), shift, bar, d, prev), "tentative step")
        eta = chain(inverse(Q), v, obs[j], inverse(obs[j+1]), inverse(v))
        require(eta == translation(eta[0][2], eta[1][2]), "error in unipotent part")
        require(mm(eta, v) == nxt, "left correction")
        noncentral_errors += mm(v, eta) != nxt
    require(noncentral_errors == 8, "order matters at every step")
    print(f"PASS  moving junction, {noncentral_errors} steps detect a wrong-side error")


def weight_check():
    """§15.3, Lemma 15.3 and (15.6), including the kernel equation."""
    def support(vectors, inner, s):
        require(F(2)/(2-s) == len(vectors), "support size")
        require(all(sum(col) == 0 for col in transpose(vectors)), "sum of weights")
        for i, x in enumerate(vectors):
            for j, y in enumerate(vectors):
                require(inner(x, y) == (s if i == j else s-2), "weight Gram entry")

    for n in range(4, 33, 2):
        vs = [tuple(int(j in (i, n-1-i))-F(2, n) for j in range(n)) for i in range(n//2)]
        support(vs, dot, 2-F(4, n))
    for r in range(5, 40, 2):
        support([(0,)*(r-1)+(sign,) for sign in (1, -1)], dot, F(1))

    # E6 chain 0-1-2-3-4, branch 2-5. Dynkin labels, simple root norm 2.
    edges = {(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)}
    cartan = tuple(tuple(2 if i == j else -int((min(i, j), max(i, j)) in edges)
                         for j in range(6)) for i in range(6))
    gram = inverse(cartan)
    highest = (1, 2, 3, 2, 1, 2)
    require(mv(cartan, highest) == eye(6)[5] and sum(highest)+1 == 12, "highest root")
    require(6*12 == 72 and 72*factorial(6) == 27*2**4*factorial(5), "E6 orbit index")
    require(6+36 == 42 < 2*27, "only one end orbit")

    def inner(u, v):
        return dot(u, mv(gram, v))

    def longest(v):
        return tuple(-v[i] for i in (4, 3, 2, 1, 0, 5))

    for node in (0, 4):
        seed = eye(6)[node]
        orbit = {seed}
        stack = [seed]
        while stack:
            v = stack.pop()
            for i, a in enumerate(v):
                w = tuple(x-a*y for x, y in zip(v, cartan[i]))
                if w not in orbit:
                    orbit.add(w)
                    stack.append(w)
        require(len(orbit) == 27, "end orbit")
        require(all(longest(v) in orbit and inner(v, v) == F(4, 3)
                    for v in orbit), "longest action")
        fixed = [v for v in orbit if longest(v) == v]
        support(fixed, inner, F(4, 3))
        require((-1)**len(fixed) == -1, "odd sign obstruction")
    print("PASS  Gram test on exterior pairs, odd D and both 27-weight E6 orbits")


def compact_split_check():
    # Two sl2 factors with independently sheared compact generators and
    # two central directions. Add the central split line and one mixed
    # generator, split modulo the compact center. Each sl2 uses (a,b,c) for
    # [[a,b],[c,-a]]. Compute the Lie closure over Q without floats.
    def bracket(x, y):
        out = []
        for k in (0, 3):
            a, b, c = x[k:k+3]
            d, e, f = y[k:k+3]
            out.extend((b*f-c*e, 2*(a*e-b*d), 2*(c*d-a*f)))
        return tuple(out)+(0, 0)

    def dimension(generators):
        pivots = {}
        pending = list(generators)
        while pending:
            w = tuple(map(F, pending.pop()))
            for j in sorted(pivots):
                w = tuple(a-w[j]*b for a, b in zip(w, pivots[j]))
            if not any(w):
                continue
            j = next(i for i, x in enumerate(w) if x)
            w = tuple(a/w[j] for a in w)
            pending.extend(bracket(w, b) for b in pivots.values())
            pivots[j] = w
        return len(pivots)

    for u, v in product(range(-3, 4), repeat=2):
        compact = [(u, -1-u*u, 1, 0, 0, 0, 0, 0),
                   (0, 0, 0, v, -1-v*v, 1, 0, 0), eye(8)[6]]
        generators = compact+[eye(8)[7]]
        require(dimension(generators) == 4, "compact and central alone")
        require(dimension(generators+[eye(8)[0]]) == 6, "split misses a factor")
        require(dimension(generators+[(1, 0, 0, 2, 0, 0, 1, 3)]) == 8,
                "mixed split directions")
    print("PASS  49 relative positions for two simple ideals and two central lines")


def torsion_example():
    """Check the cubic Heisenberg action with an involution."""
    def law(g, x):
        a, b, c = g
        u, v, w = x
        return a+u, b+v, c+w+a*v

    def swap(point):
        x, y, z = point
        return y, x, x*y-z

    def shear(point, sign):
        x, y, z = point
        return x, y, z+sign*x*x*y

    def polynomial(g, bit, point):
        a, b, c = g
        x, y, z = point
        if bit:
            return a+y, b+x, x*y-z+x*x*y+c+a*x+(a+y)**2*(b+x)
        return a+x, b+y, z-x*x*y+c+a*y+(a+x)**2*(b+y)

    grid = list(product(range(-2, 3), repeat=3))
    for g, point in product(grid, repeat=2):
        require(swap(swap(g)) == g, "torsion order")
        require(swap(law(g, point)) == law(swap(g), swap(point)), "automorphism")
        for bit in (0, 1):
            prev = shear(point, -1)
            actual = shear(law(g, swap(prev) if bit else prev), 1)
            require(polynomial(g, bit, point) == actual, "conjugacy formula")
    require(2*len(grid)**2 == 31250, "torsion evaluations")
    print(f"PASS  {2*len(grid)**2} evaluations in the nonlinear torsion example")


def degree_and_index_check():
    """BCH, §17.1 and Appendix B. Compare independent coefficient/order formulas."""
    # Invert (exp(z)-1)/z, then compare the even coefficients with the recurrence.
    f = [F(1)]
    for k in range(1, 33):
        f.append(-sum(f[k-j]/factorial(j+1) for j in range(1, k+1)))
    require(f[1] == -F(1, 2) and f[2] == F(1, 12), "initial BCH coefficients")
    for j in range(2, 17):
        require((2*j+1)*f[2*j] == -sum(f[2*i]*f[2*(j-i)] for i in range(1, j)),
                "BCH recurrence")
    for b in range(2, 15):
        require(2*b+2 > b+2 > b+1 > 2, "uncancelled powers in a plane conjugacy")
    for c in range(1, 34):
        require(max([1]+[j for j in range(c) if f[j]]) == max(1, 2*((c-1)//2)),
                "sharp translation degree")
    for n, b in product(range(1, 11), range(1, 16)):
        ell = (n-1)*b+1
        for step in range(1, n+1):
            # At length > 1, a bracket made solely of the top term vanishes.
            bound = ell if step == 1 else step*ell-1
            require(max([ell]+[j*ell-1 for j in range(2, step+1)]) == bound,
                    "bracket length and cofactor degree")
        if n == 2:
            m = b+2
            require(ell == min(m-1, ell**(n-1)) == b+1, "plane attainment")

    def val(x, p):
        require(x > 0, "valuation domain")
        count = 0
        while x % p == 0:
            x //= p
            count += 1
        return count

    primes = [p for p in range(2, 50) if all(p % i for i in range(2, p))]
    for n in range(1, 41):
        for p in primes:
            r = n//(p-1)
            b = r + val(factorial(r), p)
            require(b == val(p**r*factorial(r), p), "attaining block group")
            if p == 2:
                require(sum(val(3**i-1, 2) for i in range(1, n+1)) == b+n//2,
                        "linear group at 3")
            else:
                q = next(q for q in primes if q > 2 and q != p
                         and all(pow(q, i, p) != 1 for i in range(1, p-1))
                         and pow(q, p-1, p*p) != 1)
                require(sum(val(q**i-1, p) for i in range(1, n+1)) == b,
                        "odd-prime exponent")
    for d, m in product(range(2, 33), range(1, 21)):
        s = d.bit_length()-1
        bound = (2+s)*(m-1)+val(factorial(m), 2)
        for fdeg in range(1, d+1):
            require(sum(val(3**(fdeg*i)-1, 2) for i in range(2, m+1)) <= bound,
                    "projective valuation")
        require(max(2+s, 1+2*val(d, 2)) <= d+val(factorial(d), 2), "orbit coefficients")
        require(bound+1+2*val(d, 2) <= d*m+val(factorial(d*m), 2), "orbit bound")
    print("PASS  BCH degrees, plane attainment and universal index valuations")


def comparison_check():
    """Allocation (4.1)–(4.4), signature (8.9), margins (9.10), and §15."""
    def cost(n):
        return F((n-1)*(n+2), 2)

    for p, n in product(range(1, 21), repeat=2):
        require(F(4*p*n, p+n) == p+n-F((p-n)**2, p+n), "signature at the threshold")
    require(F(4*3*4, 3+4) == F(48, 7) < 7 and 4*3 == 12, "signature (3,4)")
    for n in range(2, 65):
        for k in range(2, n+1):
            gap = n*k - n - cost(k)
            require(gap >= 0 and (gap == 0) == (k == n == 2), "tensor allocation")
        require(n*n > 2*F(n*n-1, 2), "conjugate-pair saving")
        require(max(comb(n, j) for j in range(n+1)) == comb(n, n//2),
                "Cauchy-Binet rank parameter")
        if n >= 3:
            require(n*(n-1) > cost(n) and comb(n, 2)+n == cost(n)+1,
                    "special linear exclusions")
            require(6*(comb(n, 3)-cost(n)) == (n-6)*(n*n-1), "third exterior power")
            require(2*n+1+2**n > n*(n+1), "B spin exclusion")
        if n >= 5:
            require(8*comb(n, 3) > n*n and 2**(n-1)+2*n > n*n, "D exclusions")
    for q in range(3, 42, 2):
        # The four rows in (4.4), with m odd, j even, r odd.
        m, j, r = q, q+1, q+2
        rows = ((2*q, 2*q+1), (2*(m-1), 2*m), (comb(j, 2), comb(j, 2)), (2*r, 2*r))
        require(tuple(cost_ - model for model, cost_ in rows) == (1, 2, 0, 0),
                "individual projection savings")
        require(F(4*q*(q+1), 2*q+1) < 2*q+1, "real plane integrality")
        require((2+F(1, 2*(m-1)))*(m-1) == 2*(m-1)+F(1, 2), "odd middle margin")
        require((2+2*F(1, 4*r))*r == 2*r+F(1, 2), "equal signature margin")
    for p, n in product(range(1, 41), repeat=2):
        eta = F((p-n)**2, 8*p*n)
        bound = (2+2*eta)*F(2*p*n, p+n)
        require(bound == p+n-F((p-n)**2, 2*(p+n)), "imbalance saving")
        require((bound < p+n) == (p != n), "strict exactly off diagonal")
    for m in range(1, 301):
        require(F(1, 2)+F(1, 24*m) < F(1, 2)+F(1, 6*m), "purely complex margin")
    # K=(8p)^e with e integral. The strict gap is separate from the margins.
    for p, d, gap in product((1, 2, 8, 69), range(1, 21), (F(1, 2), F(1, 100))):
        coeff = 4*p*(2*d+1)
        e = int(coeff/gap)+1
        require(F(coeff, e) < gap and e >= 2*(d+1).bit_length(), "strict escape gap")
        require(F(coeff, e-1) >= gap, "gap endpoint excluded")
    for a in range(1, 9):
        for b in range(1, 6):
            # d'=a^2, l=b^2, alpha=1, beta=2, so the radii are rational.
            radius = F(1, 2*a*a*b*(a*a+a))
            r, M = radius/2, 3
            require(r/(2*M) == radius/(4*M) and r-M*(r/(2*M)) == radius/4,
                    "independent perturbations of a common ball")
    for j in range(1, 61):
        require(abs(3*(j//2) + j%2 - F(3*j, 2)) <= F(1, 2), "tracking example")
        for nu in (F(1), F(3, 2), F(199, 100)):
            require(nu**(j+1)*F(1, 2)**j == nu*(nu/2)**j and nu/2 < 1, "error ratio")
    print("PASS  tensor costs, four comparison rows, return margins and ball radii")


def shift_gauge_check():
    """§17.4. Use a polynomial frame at the two lengths 1 and sqrt(2) in a rational
    block representation of Q(sqrt(2)). The coefficient matrices vary with t.
    """
    def quadratic(a, b=0):
        return ((a, 2*b), (b, a))

    def blocks(rows):
        return tuple(tuple(x for block in row for x in block[i])
                     for row in rows for i in range(2))

    one, zero = eye(2), quadratic(0)
    def frame(t):
        return blocks(((one, t, mm(t, t)), (zero, one, t), (zero, zero, one)))

    def add(t, u):
        return tuple(tuple(a+b for a, b in zip(x, y)) for x, y in zip(t, u))

    def diagonal(a, b):
        return blocks(((quadratic(a), zero, zero), (zero, quadratic(b), zero),
                       (zero, zero, one)))

    r, s = one, quadratic(0, 1)
    dr, ds = diagonal(2, 3), diagonal(5, 7)
    require(mm(s, s) == quadratic(2), "quadratic field")
    for i, j in product(range(-2, 3), repeat=2):
        t = quadratic(i, j)
        c = frame(t)
        cr, cs, crs = (frame(add(t, a)) for a in (r, s, add(r, s)))
        br, bs = chain(inverse(cr), dr, c), chain(inverse(cs), ds, c)
        bsr, brs = chain(inverse(crs), ds, cr), chain(inverse(crs), dr, cs)
        require(mm(bsr, br) == mm(brs, bs), "commuting translations")
        require(chain(cr, br, inverse(c)) == dr and chain(cs, bs, inverse(c)) == ds,
                "target gauge on the left")
        require(chain(inverse(cr), br, c) != dr, "wrong gauge direction")
    print("PASS  two independent shifts and the rational gauge at 25 points")


def compose(x, y):
    return tuple(x[i] for i in y)


def block_reversal(n, internal):
    result = []
    for i in range(n):
        if i not in internal:
            result.extend(range(i, len(result)-1, -1))
    return tuple(result)


def permutation_check():
    """§§6.1 and 7.4. Operators by sorting networks vs prefix ranks."""
    def word(y):
        v, steps = list(y), []
        for i in range(len(v)-1, 0, -1):
            for k in range(i):
                if v[k] > v[k+1]:
                    v[k], v[k+1] = v[k+1], v[k]
                    steps.append(k)
        return tuple(reversed(steps))

    def apply(x, steps, increasing=True):
        v = list(x)
        for k in steps:
            if (v[k] < v[k+1]) == increasing:
                v[k], v[k+1] = v[k+1], v[k]
        return tuple(v)

    def ranks(x):
        return tuple(tuple(sum(v < i for v in x[:j]) for j in range(len(x)+1))
                     for i in range(len(x)+1))

    def reflect(b, cuts):
        return frozenset(min(b[k], b[k+1]) for k in cuts)

    pairs = 0
    for n in range(1, 6):
        unit = tuple(range(n))
        gens = {y: word(y) for y in permutations(unit)}
        rank = {x: ranks(x) for x in gens}
        cuts = range(n-1)
        blocks = {frozenset(k): block_reversal(n, k)
                  for i in range(n) for k in combinations(cuts, i)}
        for y, steps in gens.items():
            require(apply(unit, steps) == y, "reduced expression")
            for l, b in blocks.items():
                erased = apply(unit, (k for k in steps if k in l))
                require(compose(b, apply(b, steps, False)) == erased, "erasure")
        for j, bj in blocks.items():
            subsets = [k for k in blocks if k <= j]
            for k, l in product(subsets, repeat=2):
                bl = blocks[l]
                h = reflect(bl, l & reflect(bj, k))
                z = compose(bj, bl)
                require(apply(blocks[k], gens[z]) == compose(z, blocks[h]), "transport")

        if n == 3:
            x, b = (1, 0, 2), (0, 2, 1)
            allowed = {unit, x, (1, 2, 0), (2, 1, 0)}
            require(compose(x, b) in allowed and b not in allowed, "right division")
            for u, v in product(allowed, repeat=2):
                require(apply(u, gens[v]) in allowed, "closure")
                supp = frozenset(gens[u]+gens[v])
                require(blocks[supp] in allowed and compose(blocks[supp], v) in allowed,
                        "longest element and left complementation")

        indices = range(n+1)
        for x, y in product(gens, repeat=2):
            up = rank[apply(x, gens[y])]
            down = rank[apply(x, gens[y], False)]
            a, b = rank[x], rank[y]
            for i, j in product(indices, repeat=2):
                require(up[i][j] == max(a[i][t]+b[t][j]-t for t in indices), "upper ranks")
                require(down[i][j] == min(a[i][t]+j-b[t][j] for t in indices), "lower ranks")
            pairs += 1
    require(pairs == 15017, "ordered permutation pairs")
    print(f"PASS  erasure, transport, right division and both rank formulas on {pairs} pairs")


def reduced_power_check():
    """Lemma 7.6. P and the exponent determine A, hence the partition."""
    def length(p):
        return sum(a > b for i, a in enumerate(p) for b in p[i+1:])

    count = 0
    for n in range(2, 10):
        unit = tuple(range(n))
        b = unit[::-1]
        for p in permutations(unit):
            if p == unit or any(p[b[p[i]]] != b[i] for i in unit):
                continue
            step, power = length(p), p
            for r in range(2, comb(n, 2)//step+1):
                power = compose(power, p)
                if length(power) != r*step:
                    break  # A repeated crossing persists in every longer word.
                a = compose(b, power)
                cuts = {k for k in range(n-1) if a[k] > a[k+1]}
                if len(cuts) == n-1 or block_reversal(n, cuts) != a:
                    continue
                if any(p[k] > p[k+1] for k in cuts) or compose(p, compose(a, p)) != a:
                    continue
                require(all(p[k] > p[k+1] for k in set(range(n-1))-cuts), "block descents")
                block = [sum(k not in cuts for k in range(i)) for i in unit]
                parts = {}
                for i in unit:
                    parts.setdefault((block[i], block[p[i]]), []).append(i)
                intervals = {frozenset(v) for v in parts.values()}
                for v in intervals:
                    require(len(v) == max(v)-min(v)+1, "interval class")
                    for g in (p, a, b):
                        require(frozenset(g[i] for i in v) in intervals, "permuted classes")
                count += 1
    require(count == 8, "reduced powers through nine slots")
    print(f"PASS  all {count} reduced-power configurations through nine slots")


def source_check():
    """Check typeset constants separately from the finite arithmetic tests.

    A standalone copy still runs the mathematical checks without the paper.
    Only spacing is ignored in the displayed formulas, including the diagrams.
    """
    path = Path(__file__).with_name("main.tex")
    if not path.exists():
        print("SKIP  source comparison (main.tex absent)")
        return
    paper = path.read_text(encoding="utf-8")

    def compact(text):
        return "".join(text.split())

    expected = (
        # 4.4
        r"""\begin{array}{c|c|c}
             \text{individual comparison} &\text{upper bound}&
                                       \text{lower bound on } e_i b_i\\ \hline
             \text{real plane}&2q_i&2q_i+1\\
             \text{odd middle}&2(m-1)&2m\\
             \text{outside exterior pair}&\binom m2&\binom m2\\
             \text{odd }D_r&2r&2r .
          \end{array}""",
        # §7.6, rank excess
        r"""\begin{cases}
         |[t]\setminus M_h|+|u((t,h])\setminus[h]|,&t\le h,\\
         |M_h\setminus[t]|+|u((h,t])\cap[h]|,&t\ge h .
         \end{cases}""",
        # 9.10
        r"""\begin{array}{c|c}
                \text{model}&\eta\\ \hline
                \text{case 1}&1/(2(m-1))\\
                \text{orthogonal with unequal signature }(p_+,p_-)&
                          (p_+-p_-)^2/(8p_+p_-)\\
                \text{case 2 with equal signature }(r,r)&1/(4r)\\
                \text{case 3 entirely complex, }m=\sum_i m_i&1/(24m).
          \end{array}""",
        # 13.7
        r"""\begin{array}{ll}
              w_j e\longrightarrow\mathbf E &
                              \text{on the entire forward chart of \eqref{eq:13.4}},\\
              w_j^{-1} f\longrightarrow\mathbf F &
                              \text{on the entire reverse chart},\\
              o(w_j)\longrightarrow o_0 &\text{in }\widehat J .
          \end{array}""",
        # 14.11
        r"""\begin{array}{ccc}
         W_{2,j}x_2 &\xrightarrow{\quad W_{1,j}hW_{2,j}^{-1}\quad}& W_{1,j}x_1\\
         \downarrow &&\downarrow\\
         y_2&\xrightarrow{\quad m_{1,j}H_jm_{2,j}^{-1}\quad}&y_1 .
         \end{array}""",
        # 14.12
        r"""\begin{array}{ll}
               r_{1,j}=q_{1,j}d^{-j},&
                              U_{1,j}=r_{1,j}^{-1}m_{1,j},\\
               r_{2,j}=q_{2,j}(q_j^h)^{-1}d^{-j},&
                              U_{2,j}=r_{2,j}^{-1}m_{2,j}H_j^{-1}\theta .
          \end{array}""",
        # 15.6
        r"""\begin{array}{lcc}
         \text{Orbit}&s&\text{Required support}\\ \hline
         A_{m-1}\text{ exterior pair or dual}&2-4/m&m/2\\
         D_r\text{ standard, }r\text{ odd}&1&2\\
         E_6\text{ end, either choice}&4/3&3
        \end{array}""",
        # §17.1, coordinates
        r"""\begin{cases}
            \ell & s=1,\\
            s\ell-1 & s>1,
          \end{cases}""",
        # §17.1, cubic torsion
        r"""\begin{cases}
         z-x^2y+c+ay+(a+x)^2(b+y) & \epsilon=0,\\
         xy-z+x^2y+c+ax+(a+y)^2(b+x) & \epsilon=1.
         \end{cases}""",
        # §17.4, tree
        r"""\begin{cases}3&\text{always},\\2&\text{if }[\Pi:V]=\infty.\end{cases}""",
    )
    actual = re.findall(r"\\begin\{(?:array|cases)\}.*?\\end\{(?:array|cases)\}", paper, re.S)
    require(len(actual) == len(expected), "number of arrays and cases")
    for a, e in zip(actual, expected):
        require(compact(a) == compact(e), "array or case mismatch: "+e[:65])
    # Compare the constants with their surrounding signs, hypotheses and exponents.
    formulas = r"""
b_c=\max\{1,2\lfloor(c-1)/2\rfloor\}
a_1=1/12
(2j+1)a_j=-\sum_{i=1}^{j-1}a_i a_{j-i}
1{,}008
384
c_\lambda=2^{\min_{i:\lambda_i\ne0}v_2(|\lambda_i|)}
c_\lambda Q^{a-1}
(t^2x,\ t^{-2}(z-x^2)+t^4x^2)
\|[g,x]-I\|\le 2\|g-I\|\|x-I\|\|g^{-1}\|\|x^{-1}\|\le \tfrac12\|x-I\|
(3-2\sqrt2)^j\in(0,1)
(x,z)\longmapsto (x+a,z+c-ab-bx)
c_i\le r+a\le f(n):=(n-1)(n+2)/2
c_i\le (n^2-1)/2
q\ge3
m=2r+1\ge3
m\ge4
r\ge5
m_i=2q_i+1
q=3,\ k=2
(3,4)
\{123,213,231,321\}\subset S_3
P^{-1}=B P B=A P A,\qquad P^{r_0}=B A,\qquad r_0\ge2
4\cdot3=12
(1+\beta_P)(m-1)
V=\begin{pmatrix}0&X\\X^t&0\end{pmatrix}
H=\begin{pmatrix}0&Y\\Y^t&0\end{pmatrix}
1\le s<r
k=q-1
k=r-1
k\)-dimensional real skew subspace
\kappa+t\le\kappa+f(1-\kappa)=1/(2-\kappa)\le2/3
\rho^2/(1+2\rho)>1/3=(\rho-1)m
d_T+(1+2\beta_{P\mid T})\,\frac{2pn}{p+n}
d_T+p+n-(p-n)^2/(p+n)
48/7
\rho\ge1
k<(1+\rho)m-\frac{\rho^2}{1+2\rho}
\kappa=1/(1+\rho)
(2/3-\kappa)(2-\kappa)-(1-\kappa)^2=(1-2\kappa)/3\ge0
\|y\wedge x\|^2=\|y\|^2\|x\|^2+\langle y,x\rangle^2-\|YX\|_2^2
\beta_{P\mid T}<1/2+1/(6m)
d_T+2m-1
a=1/2+1/(6m)
\rho=2a=1+1/(3m)
3\rho^2-2\rho-1=(\rho-1)(3\rho+1)>0
4j\le m\le8j
j=\lfloor m/4\rfloor
p,D\ge1
K\ge(D+1)^2
K^{-1}\le a_\ell(i,j)/a_\ell(j,i)\le K
|E|\le U^{F/\log K},\qquad F=4p(2D+1)\log(8p)
z=\sqrt{K/(D+1)}
n(n-1)/(2p)\ge n^2/(4p)
n/(8p)
D!U^D\le U^{2D}
\log z\ge(\log K)/4
c_0 e^{-T_0+k\sigma}\ge c_0 e^{-h/2}
D=\max_i\binom{m_i}{\lfloor m_i/2\rfloor}
N_R\le C(1+R)^a\exp\big((b_*+F/\log K)R\big)
b_*=1\) in case 1 and \(1/2\) otherwise
F/\log K<\beta_{P\mid T}-b_*
U=e^{R+L_0}
e^{F L_0/\log K}\le e^{F L_0/(2\log(D+1))}
\begin{pmatrix}I&0&0\\ X&I&0\\ Z-X^t B_M X/2&-X^t B_M&I\end{pmatrix}
K^{-1/2}\le |D_{jj}|\le K^{1/2}
\det D=(-1)^s
2\le s_i\le k_i
F/\log K\le\eta
d_T+p_++p_- -\frac{(p_+-p_-)^2}{2(p_++p_-)}
\beta_P\le1
\beta_P\le1/2
t_1\le2t_2
\beta_{P\mid T}>1/2
d_{T'}+\sum_{i\in P'}e_i m_i-1
2s(h)+(4+n)v_*\in B_0
K\ge1$, $\lambda>0
\sum_{j=0}^{\min(h,t)}\binom{t}{j}\binom{h+1}{j+1}B^j K^{j+1}\lambda^{t-j}
\kappa M_*^{b+1}
\lambda=1/2
B_j^2+Q(B_j z_j)=I
\frac{\alpha}{2d'\sqrt l}\le \sigma_{\min}(B'_R F_R)
\|B'_R\|\le 2\beta\sqrt{d'}\,\tau_0/h_R
G\le 4l(d')^2 F_R F_R^t
r_*=\frac{\alpha}{2d'\sqrt l\,(d'+\sqrt{d'})}
\min(1,r_*/2)
r=r_*/2
M=\beta+1
\|R_g-I\|\le r/(2M)
B(v_*,r/2)
r/(2\|D\|)>0
\sum_{j\ge0}L_j<\infty
B(v,\rho/2)
O(R^{-2}+L_j/R)
\|f_{a,j+1}-f_{a,j}\|=O(2^{-j})
r_{j+1}=\bar r_2 d^{j+1} Q_j d^{-j-1}=\bar r_2 Q_j
U_{2,j+1}=\eta_{2,j+1}V'
\eta_{2,j+1}=Q_j^{-1}V'(\widetilde H_j\widetilde H_{j+1}^{-1})(V')^{-1}\in\mathcal N
\le\nu_0<2
C''(1+j)^c(\nu_0/2)^j
2q+1+2^q>q(q+1)=r+a
6\big(\binom m3-(m-1)(m+2)/2\big)=(m-6)(m^2-1)
(m,k)=(6,3)
8\binom r3>r^2
2^{r-1}+2r>r^2
1,2,3,2,1,2
72\cdot 6!
6+36=42
2^4 5!
27+27>42
2I_k+(s-2)\mathbf 1\mathbf 1^t
k=2/(2-s)
4s=16/3
D_{\mathrm{selected}}\le\dim(B'/B)-1
\ell=(n-1)b+1
\deg\Psi^{-1}\le\min\{m-1,(\deg\Psi)^{n-1}\}
m\le\binom{n+b}{b}
\deg A^{-1}\le(n-1)b
m=b+2
2b+2,b+2,b+1
M(n)=\prod_{p\le n+1,\ p\ {\rm prime}}p^{r_p+v_p(r_p!)}
r_p=\lfloor n/(p-1)\rfloor
p,q\ge1
p+q=3
$cBD$
p\le2
q\le2
d_i=\deg P_i\ge2
a+s=3
a\ge2
(\sigma_a f)(t)=f(t-a)
(T_a f)(t)=B_a(t-a)f(t-a)
r\deg u_s=s\deg u_r
Q(t)=P(t)\exp(tL/r)
B_r(t)R(t)=R(t+r)D_r
C(t)=R(t)^{-1}
B_s(t+r)B_r(t)=B_r(t+s)B_s(t)
D_a(t)=C(t+a)B_a(t)C(t)^{-1}
2^{-2\deg B}
D_h(t)=C(h(t))B_h(t)C(t)^{-1}
D_h(t+r)=D_{\lambda r}D_h(t)D_r^{-1}
n\ge3
v_p(q^{(p-1)j}-1)=1+v_p(j)
n+\lfloor n/2\rfloor+v_2(n!)
dm+v_2((dm)!)
v_2(|\mu(D_\chi)|)\le1+v_2(d)
v_2(|P_\chi|)\le(2+s)(m-1)+v_2(m!)
q\equiv3\pmod8
v_2(q^{fi}-1)\le2+s+v_2(i)
(2+s)(m-1)+1+2v_2(d)+v_2(m!)
(d!)^m m!\mid(dm)!
p^r r!
15{,}017
""".strip().splitlines()
    body = compact(paper.split(r"\begin{thebibliography}", 1)[0])
    for formula in formulas:
        require(compact(formula) in body, "missing formula: "+formula)
    print(f"PASS  source matches {len(formulas)} formulas and all {len(expected)} arrays and cases")


if __name__ == "__main__":
    source_check()
    top_degree_check()
    cyclic_test()
    conjugation_check()
    graph_check()
    heisenberg_check()
    clifford_check()
    minor_check()
    filtered_product_check()
    junction_check()
    weight_check()
    compact_split_check()
    torsion_example()
    degree_and_index_check()
    comparison_check()
    shift_gauge_check()
    permutation_check()
    reduced_power_check()
    print("Finite checks only. The geometric and infinite-group arguments are on paper.")
