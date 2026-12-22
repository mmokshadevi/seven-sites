#!/usr/bin/env python3
"""Check all index-seven lower bounds and the 22-reading rules.

Python 3.10+ standard library only. Run with assertions enabled.
Frequencies have the form (v-center)/7. Everything that decides a
claim in this file uses integers, including the geometry.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, factorial, isqrt

if not __debug__:
    raise SystemExit("Use Python without -O. These certificates use assertions.")

FULL = (1, 2, 3)
DIAG = (1, 1, 1)
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
PAIRS = ((0,1), (0,2), (1,2))
ZERO = (0, 0, 0)
DIRECTIONS = (
    ((1, 0, 2), (2, -1, -2)),
    ((0, 2, 1), (-1, -2, 2)),
    ((2, 1, 0), (-2, 2, -1)),
)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def delta(a,b):
    return tuple(x-y for x,y in zip(a,b))


def sep(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))


def det(A):
    if len(A) == 1:
        return A[0][0]
    if len(A) == 2:
        return A[0][0]*A[1][1] - A[0][1]*A[1][0]
    (x,y,z),(a,b,c),(r,s,t) = A
    return x*(b*t-c*s) + y*(c*r-a*t) + z*(a*s-b*r)


def vertices(g):
    # Subtract the lexicographically first point. Every other point
    # differs from it by less than sqrt(147), hence no coordinate exceeds 12.
    assert g[0] == 1
    return tuple((x,y,z) for x,y,z in product(range(-12,13), repeat=3)
                 if (x,y,z) >= ZERO and x*x + y*y + z*z < 147
                 and (y-g[1]*x) % 7 == (z-g[2]*x) % 7 == 0)


def supports(V):
    # Every pair of contact points must be closer than the diameter.
    # Enumerate each candidate of size 1 through 4 in increasing order.
    adj = [{j for j in range(i+1, len(V)) if sep(p,V[j]) < 147}
           for i,p in enumerate(V)]

    def grow(S,U):
        for i in sorted(U):
            T = S + (V[i],)
            yield T
            if len(T) < 4:
                yield from grow(T, adj[i] & U)
    yield from grow((),set(range(len(V))))


def weights(S):
    # Barycentric coordinates of the circumcenter in the affine span.
    # The matrix is twice the Gram matrix. Symmetry permits row replacement.
    # A minimal contact set has affinely independent points and positive weights.
    if len(S) == 1:
        return (1,)
    U = [delta(p,S[0]) for p in S[1:]]
    H = [[2*dot(u,v) for v in U] for u in U]
    D = det(H)
    if D <= 0:
        return None
    B = [dot(u,u) for u in U]
    t = [det(H[:i]+[B]+H[i+1:]) for i in range(len(U))]
    w = [D-sum(t)] + t
    if min(w) <= 0:
        return None
    return w


def centers(g):
    V = vertices(g)
    C = set()
    for S in supports(V):
        w = weights(S)
        if w is None:
            continue
        d = sum(w)
        a,b,c = (sum(x*y for x,y in zip(w,col)) for col in zip(*S))
        lim = 147*d*d
        if 4*(a*a + b*b + c*c) >= lim:
            continue
        x,y,z = S[0]
        r = (x*d-a)**2 + (y*d-b)**2 + (z*d-c)**2
        if 4*r >= lim:
            continue
        assert all((u*d-a)**2+(v*d-b)**2+(t*d-c)**2 == r for u,v,t in S)
        k = gcd(a,b,c,d)
        C.add((a//k,b//k,c//k,d//k))
    return C


def at_centers(g,C):
    # Reinsert negative vectors. The center is close enough to the origin
    # for every point in its open ball to be among V or -V.
    V = vertices(g)
    U = V + tuple((-x,-y,-z) for x,y,z in V[1:])
    blocks = {}
    for a,b,c,d in sorted(C, key=lambda p:(p[3],p)):
        P = tuple((x,y,z) for x,y,z in U
                  if 4*((x*d-a)**2+(y*d-b)**2+(z*d-c)**2) < 147*d*d)
        # Recenter, and identify inversion. The actual frequency of u
        # in the returned representative is (d*u + shift)/(7*d).
        lo,hi = min(P),max(P)
        Q = tuple(sorted(delta(p,lo) for p in P))
        R = tuple(sorted(delta(hi,p) for p in P))
        if Q <= R:
            T = Q
            shift = tuple(d*x-y for x,y in zip(lo,(a,b,c)))
        else:
            T = R
            shift = tuple(y-d*x for x,y in zip(hi,(a,b,c)))
        if T not in blocks:
            blocks[T] = d,shift
    return blocks


def maximal(blocks):
    # All patterns start at zero. Test containment in every translation
    # and inversion of previous larger patterns that also contains zero.
    known = []
    out = {}
    for P in sorted(blocks, key=lambda q:(-len(q),q)):
        S = set(P)
        if any(S <= T for T in known):
            continue
        for q in P:
            known.append({delta(v,q) for v in P})
            known.append({delta(q,v) for v in P})
        out[P] = blocks[P]
    return out


def patterns(g):
    C = centers(g)
    B = at_centers(g,C)
    M = maximal(B)
    counts = {DIAG:(7365,366,{19:3,20:18,21:36,22:22}),
              FULL:(4768,303,{19:4,20:6,21:15,22:6,23:3,25:1})}
    assert (len(C),len(B),Counter(map(len,M))) == counts[g]
    for P,(d,h) in M.items():
        assert ZERO in P
        for x,y,z in P:
            assert (y-g[1]*x) % 7 == (z-g[2]*x) % 7 == 0
            assert 4*sum((d*r+s)**2 for r,s in zip((x,y,z),h)) < 147*d*d
    print(g, len(C), 'centers,', len(M), 'maximal patterns', dict(Counter(map(len,M))),flush=True)
    return M


def heights_gradients(A):
    return [(r,()) for r in range(7)] + [(r,(e,)) for r in A for e in AXES]


def cartesian(A,leave):
    # The omitted label for each mixed entry follows the order xy, xz, yz.
    assert len(set(A)) == 3 and len(leave) == 3 and set(leave) <= set(A)
    return heights_gradients(A) + [(r,(AXES[i],AXES[j])) for (i,j),l in zip(PAIRS,leave)
                                   for r in A if r != l]


def scheme(name):
    if name == 'full':
        return heights_gradients((0,1,2,4)) + [(0,(d,d)) for d in AXES] + [
            (0,(d,e)) for d,e in combinations(AXES,2)]
    if name == 'cartesian':
        return cartesian((0,1,4),(0,0,0))
    assert name == 'directional'
    return heights_gradients((0,2,4)) + [(r,(v,v)) for r,pair in zip((0,2,4),DIRECTIONS)
                                         for v in pair]

def prime(q):
    return q >= 2 and all(q % k for k in range(2,isqrt(q)+1))


def mod_rank(P,rows,q,z):
    # Evaluate over F_q. Omitting nonzero directional normalization and
    # row factors is harmless for the implication to characteristic zero.
    powers = tuple(pow(z,i,q) for i in range(7))
    pivots = {}
    for r,ops in rows:
        a = [powers[x[0]*r % 7] for x in P]
        for op in ops:
            a = [(v*dot(op,x)) % q for x,v in zip(P,a)]
        for i,v in enumerate(a):
            if v == 0:
                continue
            if i not in pivots:
                inv = pow(v,-1,q)
                pivots[i] = tuple(x*inv % q for x in a)
                break
            b = pivots[i]
            for j in range(i+1,len(a)):
                a[j] = (a[j]-v*b[j]) % q
        if len(pivots) == len(P):
            break
    return len(pivots)


def root_ok(q,z):
    return prime(q) and 1 < z < q and pow(z,7,q) == 1


PRIMES = ((65521,5862),(998244353,530734902))


def passes(P,rows):
    return mod_rank(P,rows,*PRIMES[0]) == len(P)


def zero_determinant(P,rows):
    """Prove singularity for a square matrix with Cartesian rows.

    The determinant belongs to Z[z]/(z^7-1). Every coefficient has
    absolute value <= n! * 12^(total derivative order). If it vanishes
    at all six primitive seventh roots mod q, the seven coefficients
    agree mod q. Enough distinct primes give equality over Z.
    """
    assert len(P) == len(rows) and max(abs(x) for v in P for x in v) <= 12
    assert all(v in AXES for _,ops in rows for v in ops)
    bound = 2*factorial(len(P))*12**sum(len(ops) for _,ops in rows)
    d,q = 1,140001
    while d <= bound:
        q += 14
        if not prime(q):
            continue
        z = next(v for i in range(2,q) if (v := pow(i,(q-1)//7,q)) != 1)
        assert root_ok(q,z)
        if any(mod_rank(P,rows,q,pow(z,a,q)) == len(P) for a in range(1,7)):
            return False
        d *= q
    return True


def representative(A,L):
    # A site translation, a common reversal and an axis permutation.
    # Permuting the three axes realizes every permutation of the three pairs.
    return min((tuple(sorted(sign*(r-t)%7 for r in A)),
                tuple(sorted(sign*(r-t)%7 for r in L)))
               for t in A for sign in (-1,1))


def prediction(A,L):
    # A finite 3-term progression in Z/7 has a unique middle term, if any.
    mid = [a for a in A if (3*a - sum(A)) % 7 == 0]
    assert len(mid) <= 1
    return not mid or mid[0] not in L


def classify(M):
    counts = Counter()
    for A in combinations(range(7),3):
        for L in product(A,repeat=3):
            rep = representative(A,L)
            assert prediction(*rep) == prediction(A,L)
            counts[rep] += 1
    assert len(counts) == 28 and sum(counts.values()) == 945
    good = 0
    for A,L in sorted(counts):
        rows = cartesian(A,L)
        if prediction(A,L):
            assert all(passes(P,rows) for P in M), (A,L)
            good += counts[A,L]
        else:
            assert any(len(P)==22 and not passes(P,rows) and zero_determinant(P,rows)
                       for P in M), (A,L)
    assert good == 546
    print('Cartesian classification:',good,'of 945 schedules succeed,',
          len(counts),'symmetry representatives.',flush=True)

def lines(g):
    return min(tuple(a*x % 7 for x in g) for a in range(1,7))


def orbit(g):
    return {lines(tuple(x*s for x,s in zip(h,signs)))
            for h in permutations(g) for signs in product((-1,1),repeat=3)}


def count_group(g,t,n):
    # Frequencies t/n + k*g/7 modulo integers. Every coordinate has
    # at most two admissible lifts since the radius is below one.
    assert n%7 == 0
    sizes = []
    for k in range(7):
        a,b,c = ((x+k*y*(n//7))%n for x,y in zip(t,g))
        sizes.append(sum(4*(u*u+v*v+w*w)<3*n*n
                         for u,v,w in product((a,a-n),(b,b-n),(c,c-n))))
    return sizes


def lower_bounds():
    table = [
        ((1,0,0), (0,10,14), 28, 3),
        ((1,1,0), (2,14,14), 26, 6),
        ((1,2,0), (0,0,12), 24, 12),
        (DIAG,    (0,14,14), 22, 4),
        ((1,1,2), (1,1,22), 23, 12),
        ((1,1,3), (1,1,21), 23, 12),
        (FULL,    (2,14,18), 25, 8),
    ]
    seen = set()
    for g,t,n,h in table:
        Q = orbit(g)
        assert not (seen & Q) and len(Q) == h
        assert sum(count_group(g,t,28)) == n
        seen |= Q
    assert seen == {lines(g) for g in product(range(7),repeat=3) if g != ZERO}
    assert len(seen) == 57
    print('All 57 index-seven lattices need at least 22 rows. Only the diagonal type',
          'can use exactly 22.',flush=True)


def small_period():
    # Physical cube of side exactly seven, g=(1,2,3).
    # Subtracting the frequency origin preserves rank by the nesting of the rows.
    sizes = Counter()
    for b,c in product(range(7),repeat=2):
        Q = []
        for k in range(7):
            a = tuple((x+k*y)%7 for x,y in zip((0,b,c),FULL))
            for u in product(*[(x,x-7) for x in a]):
                if 4*dot(u,u) < 147:
                    Q.append(delta(u,(0,b,c)))
        sizes[len(Q)] += 1
        for tails in combinations(range(1,7),2):
            rows = heights_gradients((0,)+tails) + scheme('full')[-6:]
            assert passes(Q,rows)
    assert sizes == {13:2,17:6,19:27,20:12,22:2}
    assert sum(i*j for i,j in sizes.items()) == 925
    print('Side-seven cube: 925 modes, 49 systems, maximum 22. All 15 triples pass.')


def main():
    assert all(root_ok(*pair) for pair in PRIMES)
    lower_bounds()
    small_period()
    for g,names in ((FULL,('full',)), (DIAG,('cartesian','directional'))):
        blocks = patterns(g)
        for name in names:
            rows = scheme(name)
            assert all(mod_rank(P,rows,q,z) == len(P) for P in blocks for q,z in PRIMES)
            print(name, len(rows),'rows, all patterns have full column rank at both primes.')
        if g == DIAG:
            classify(blocks)
    print('All seven-site checks passed.')


if __name__ == '__main__':
    main()
