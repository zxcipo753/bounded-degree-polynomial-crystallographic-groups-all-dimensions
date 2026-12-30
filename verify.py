#!/usr/bin/env python3
"""Finite, exact checks for the polynomial reduction and dimension estimates.

Run with python3 -IB -W error verify.py. Standard library only.
For the proofs see §§1–4 and Appendices B–C of the paper and the cited results of Peng–Wu (Zenodo 10.5281/zenodo.25781130).
"""

from fractions import Fraction as F
from functools import reduce
from itertools import combinations, product
from math import comb, gcd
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
    for m in range(1, 301):
        rho = 1 + F(1, 3*m)
        kappa = 1/(1+rho)
        require((1+rho)*m-rho**2/(1+2*rho) < 2*m, "strict integer saving")
        require(kappa+(1-kappa)**2/(2-kappa) == 1/(2-kappa) < F(2, 3),
                "scalar trace threshold")
    print(f"PASS  {total} Clifford products and 300 rational threshold tests")


def minor_check():
    # Two rank-two arrays (a sum of two separable products each).
    # The two restrictions in Peng–Wu (Zenodo 10.5281/zenodo.25781130), §6.1, Lemma 6.1.
    n, k, z = 8, 27, 3  # rank bound 2, z^2 = K/3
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
    require(min(small, corner) > 0, "exercise both alternatives")
    print(f"PASS  rank-two restrictions, {small} by entry and {corner} by minor")


def filtered_product_check():
    # Scalars on the graded pieces, dimensions 1 through 5. We allow
    # diagonal expansion on some individual steps even when lambda < 1.
    rng = Random(1102)
    checked = 0
    for size, lam in product(range(1, 6), (F(1, 2), F(3, 2))):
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
    print(f"PASS  {checked} exact filtered intervals")


def junction_check():
    """Peng–Wu (Zenodo 10.5281/zenodo.25781130), §11.4, (11.12), (11.14)–(11.16). h_T and d need not commute."""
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
    require(noncentral_errors, "order of multiplication must matter")
    print(f"PASS  moving junction, {noncentral_errors} steps detect a wrong-side error")


def weight_check():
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
    print(f"PASS  {2*len(grid)**2} evaluations in the nonlinear torsion example")


if __name__ == "__main__":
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
    print("Finite checks only. The geometric and infinite-group arguments are on paper.")
