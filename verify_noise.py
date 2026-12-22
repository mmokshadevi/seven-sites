#!/usr/bin/env python3
"""Uniform noise bounds for the 25- and 22-reading designs.

Numerical linear algebra only proposes witnesses. The inequalities,
coverage, exclusion tests and rounding errors use integer or rational
arithmetic. All matrix products used as certificates are checked against
signed 64-bit overflow. The few larger squares use Python integers.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
import numpy as np
from verify_seven import (FULL, DIAG, ZERO, scheme, dot, sep, weights,
                          cartesian, representative, patterns, prediction)

if not __debug__:
    raise SystemExit("Use Python without -O. These certificates use assertions.")


def size2(a):
    return dot(a,a)


def radius2(d):
    # Squared distance from 0 to [d,d+1] for integral d.
    return max(0, d, -1-d)**2


def raw_boxes(g, M):
    """Closed cubes covering [-1/2,1/2] x [-7/2,7/2]^2.

    Each box is represented by its lower corner in units of 1/M.
    The half-open version of this region is fundamental because g[0]=1.
    No component of v outside [-10,10] is possible. Its magnitude after
    translation would be at least 11-7/2 > sqrt(147)/2.
    """
    assert g[0] == 1 and M >= 2 and M % 2 == 0
    lim = 147 * M * M // 4
    length = 7*M
    # Tabulate distances by component, slot number, and box coordinate.
    @lru_cache(None)
    def axes(c, t):
        return tuple(tuple((v, radius2(v*M+t)) for v in range(-10,11)
                           if (v-c*k) % 7 == 0 and radius2(v*M+t) < lim)
                     for k in range(7))

    wide = range(-length//2, length//2)
    for i in range(-M//2, M//2):
        X = axes(g[0], i)
        for j in wide:
            Y = axes(g[1], j)
            plane = tuple(tuple((x, y, lim-a-b) for x, a in U for y, b in V if a+b < lim)
                          for U, V in zip(X,Y))
            for h in wide:
                Z = axes(g[2], h)
                P = tuple((x,y,z) for T, W in zip(plane,Z) for x,y,r in T for z,c in W if c < r)
                yield P, (i,j,h)


def compatible_cover(P):
    """Split incompatible pairs. Every legal subset survives in some branch.

    We include all pair types, including pairs in different slots. Equality
    in the squared-diameter test is already incompatible for the open ball.
    """
    for j in range(1,len(P)):
        x,y,z = P[j]
        for i in range(j):
            a,b,c = P[i]
            if (a-x)**2 + (b-y)**2 + (c-z)**2 >= 147:
                yield from compatible_cover(P[:i]+P[i+1:])
                yield from compatible_cover(P[:j]+P[j+1:])
                return
    yield P


def add_box(table, P, low, high):
    if P in table:
        lo, hi = table[P]
        low = tuple(min(x,y) for x,y in zip(lo,low))
        high = tuple(max(x,y) for x,y in zip(hi,high))
    table[P] = low, high


def cover(g, M):
    raw = {}
    count = 0
    for P, q in raw_boxes(g, M):
        count += 1
        add_box(raw, P, q, tuple(x+1 for x in q))
    assert count == 49*M**3
    table = {}
    for P, (lo,hi) in raw.items():
        for Q in compatible_cover(P):
            add_box(table, Q, lo, hi)
    return table


S = 10**7
# Integers approximating S times the real and imaginary parts of exp(2 pi i k/7).
PH = ((S,0),(6234898,7818315),(-2225209,9749279),(-9009689,4338837),
      (-9009689,-4338837),(-2225209,-9749279),(6234898,-7818315))


HIGH = 10**10
HIGH_PHASE = ((HIGH,0),(6234898019,7818314825),(-2225209340,9749279122),
              (-9009688679,4338837391),(-9009688679,-4338837391),
              (-2225209340,-9749279122),(6234898019,-7818314825))


def phases(S=S,PH=PH):
    # t = 2 cos(2 pi/7) is in (1,2). The equation comes from
    # 1+z+...+z^6=0. The polynomial is strictly increasing on [1,2].
    def f(t):
        return t**3 + t**2 - 2*t - 1
    a,b = F(124697960371746,10**14), F(124697960371747,10**14)
    assert 1 < a < b < 2 and f(a) < 0 < f(b)
    # The next three functions are increasing on this interval.
    funcs = (lambda t:t/2, lambda t:(t*t-2)/2, lambda t:(t**3-3*t)/2)
    assert PH[0] == (S,0)
    for k,g in enumerate(funcs,1):
        x,y = PH[k]
        lo,hi = S*g(a), S*g(b)
        assert x-1 < lo < hi < x+1 and lo*hi > 0
        assert y > 1 and (y-1)**2 < S*S-max(lo*lo,hi*hi)
        assert S*S-min(lo*lo,hi*hi) < (y+1)**2
        assert PH[7-k] == (x,-y)


def ceilroot(n):
    k = isqrt(n)
    return k if k*k == n else k+1


def split_triangle(P):
    # A few over-cover sets contain a triangle whose minimum enclosing
    # radius just exceeds the cutoff. Prove the exclusion by averaging
    # squared distances with explicit nonnegative integer weights.
    for T in combinations(P,3):
        if sorted(sep(x,y) for x,y in combinations(T,2)) != [66,125,131]:
            continue
        w = weights(T)
        assert min(w)>0
        var = sum(w[i]*w[j]*sep(T[i],T[j]) for i,j in combinations(range(3),2))
        assert 4*var >= 147*sum(w)**2
        return [tuple(x for x in P if x!=t) for t in T]
    raise AssertionError(('unverified block',P))


def round_matrix(P,rows,d,h,PH=PH):
    # Frequency (d*p + h)/(7*d). Drop common row phases.
    # Each entry of A differs from X/S by less than 4/S:
    # each component has error <= (2 + 1/2)/S and 2.5 sqrt(2) < 4.
    v = [tuple(x*d+y for x,y in zip(p,h)) for p in P]
    D = 7*d
    re,im = [],[]
    for r,ops in rows:
        a = b = 1
        L,R = [],[]
        for p,q in zip(P,v):
            if not ops:
                a,b = 1,1
            elif len(ops)==1:
                u, = ops
                assert size2(u)==1
                a,b = dot(u,q),D
            else:
                u,t = ops
                w = isqrt(size2(u)*size2(t))
                assert w*w == size2(u)*size2(t) and w>0
                a,b = dot(u,q)*dot(t,q),D*D*w
            assert abs(a)<=2*b
            x,y = PH[(r*p[0])%7]
            L.append((a*x+b//2)//b)
            R.append((a*y+b//2)//b)
        re.append(L)
        im.append(R)
    return np.array(re,dtype=np.int64),np.array(im,dtype=np.int64)


def magnitude(A):
    return int(max(abs(int(A.min())),abs(int(A.max()))))


def product_pair(A,B,C,D):
    # Complex matrix product. Each real or imaginary output component is
    # a sum of at most 2*k scalar products. Check before multiplying.
    assert A.dtype == B.dtype == C.dtype == D.dtype == np.int64
    k = A.shape[1]
    assert 2*k*max(magnitude(A),magnitude(B))*max(magnitude(C),magnitude(D)) < 2**63 - S*S
    return A@C - B@D, A@D + B@C


def frobenius2(A,B):
    return sum(x*x for X in (A,B) for x in X.ravel().tolist())


def nearby_inverse(P,bbox,rows,M,first,second):
    # Bound inverse gain at the center, then shear to the entire box.
    lo,hi = bbox
    h = tuple(x+y for x,y in zip(lo,hi))
    X,Y = round_matrix(P,rows,2*M,h)
    n,m = X.shape
    assert n<=25 and m<=n
    # Floating-point proposal. It need not be the best left inverse.
    floating = np.linalg.pinv((X+1j*Y)/S)
    if not np.all(np.isfinite(floating)) or np.max(np.abs(floating)) > 28:
        return None
    U = np.rint(S*floating.real).astype(np.int64)
    V = np.rint(S*floating.imag).astype(np.int64)
    if max(magnitude(U),magnitude(V)) > 28*S:
        return None
    # Fourth power trace controls the squared operator norm of the
    # integer matrix U+iV. Squaring again uses arbitrary-precision ints.
    A,B = product_pair(U,V,U.T,-V.T)
    bound = ceilroot(ceilroot(frobenius2(A,B)))
    C,D = product_pair(U,V,X,Y)
    C -= S*S*np.eye(m,dtype=np.int64)
    error = ceilroot(frobenius2(C,D)) + 100*bound
    if error >= S*S:
        return None
    delta = F(ceilroot(S*S*sum((x-y)**2 for x,y in zip(lo,hi))),14*M*S)
    shear = 1 + first*delta + second*delta**2
    gain = F(ceilroot(7*S*S)*bound,S*S-error)*shear
    return gain, F(error,S*S)


def bound_all(T,rows,M,first,second):
    worst = F(0)
    residual = F(0)
    extra = 0
    for P,bbox in T.items():
        result = nearby_inverse(P,bbox,rows,M,first,second)
        if result is None:
            results = [nearby_inverse(Q,bbox,rows,M,first,second) for Q in split_triangle(P)]
            extra += 1
        else:
            results = [result]
        for res in results:
            assert res is not None
            g,e = res
            worst = max(worst,g)
            residual = max(residual,e)
    return worst,residual,extra


def lower_gain(P,center,rows):
    # Test at a certified legal constellation. Round a proposed right
    # singular vector. No SVD accuracy assumption enters the lower bound.
    d,h = center
    assert all(4*sum((x*d+u)**2 for x,u in zip(p,h)) < 147*d*d for p in P)
    X,Y = round_matrix(P,rows,d,h)
    assert max(X.shape)<=25
    _,_,Vh = np.linalg.svd(X+1j*Y,full_matrices=False)
    u = Vh[-1].conj()
    assert np.isfinite(u).all() and np.max(np.abs(u))<2
    a = np.rint(S*u.real).astype(np.int64)[:,None]
    b = np.rint(S*u.imag).astype(np.int64)[:,None]
    C,D = product_pair(X,Y,a,b)
    norm2 = frobenius2(a,b)
    assert norm2 > 0
    return F(S*isqrt(7*norm2),ceilroot(frobenius2(C,D))+100*ceilroot(norm2))


def witnesses(M,rows):
    return max(lower_gain(P,center,rows) for P,center in M.items())


# The two best schedule types are close. At the hard square systems we
# check sharper bounds using a finer phase table and Python integers.
def big_round(z):
    assert np.isfinite(z).all() and np.max(np.abs(z)) < 1000
    return tuple(np.rint(A*HIGH).astype(np.int64).astype(object)
                 for A in (z.real,z.imag))


def big_product(A,B,C,D):
    assert A.dtype == B.dtype == C.dtype == D.dtype == object
    return A@C - B@D, A@D + B@C


def fine_gain(P,center,rows,upper):
    d,h = center
    n,m = len(rows),len(P)
    assert m == n == 22
    S = HIGH
    X,Y = (v.astype(object) for v in round_matrix(P,rows,d,h,HIGH_PHASE))
    proposed = (X.astype(float) + 1j*Y.astype(float))/S
    if not upper:
        # A lower bound must come from an actual, strictly legal pattern.
        assert all(4*sum((x*d+u)**2 for x,u in zip(p,h)) < 147*d*d for p in P)
        a,b = big_round(np.linalg.svd(proposed)[2][-1].conj()[:,None])
        C,D = big_product(X,Y,a,b)
        c2 = frobenius2(a,b)
        assert c2 > 0
        return F(S*isqrt(7*c2),ceilroot(frobenius2(C,D))+100*ceilroot(c2))
    # Approximate inverse B and a trial leading eigenvector w of G=B B*.
    B = np.linalg.inv(proposed)
    U,V = big_round(B)
    a,b = big_round(np.linalg.svd(B)[0][:,:1])
    C,D = big_product(U.T,-V.T,a,b)
    M,N = big_product(U,V,C,D)
    c2 = frobenius2(a,b)
    rho = F(frobenius2(C,D),c2)
    variance = F(frobenius2(M,N),c2) - rho**2
    trace = frobenius2(U,V)
    assert 2*rho > trace and variance >= 0
    lam = rho + variance/(2*rho-trace)
    bound = ceilroot(-(-lam.numerator//lam.denominator))
    C,D = big_product(U,V,X,Y)
    C -= S*S*np.eye(m,dtype=object)
    residual = ceilroot(frobenius2(C,D)) + 100*bound
    assert residual < S*S
    return F(ceilroot(7*S*S)*bound,S*S-residual)


def canonical(P):
    from verify_seven import delta
    return min(tuple(sorted(delta(x,min(P)) for x in P)),
               tuple(sorted(delta(max(P),x) for x in P)))


def cross3(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))


def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def times(t,v):
    return tuple(t*x for x in v)


def integral(u):
    from math import lcm
    d = lcm(*(x.denominator for x in u))
    return d,tuple(int(d*x) for x in u)


def contact_prism(P,center):
    # Return a shift c, slack, an integer normal and a rational triangle.
    # All legal shifts are in c+t*n + (slack-t*t*|n|^2) * triangle.
    from math import gcd
    d,h = center
    c = tuple(F(x,d) for x in h)
    p = [plus(v,c) for v in P]
    r2 = max(map(size2,p))
    j,k,l = (v for v in p if size2(v)==r2)
    assert 0 < r2 < F(147,4)
    _,normal = integral(cross3(diff(j,k),diff(j,l)))
    n = tuple(x//gcd(*normal) for x in normal)
    assert size2(n)>0 and all(dot(n,u)==0 for u in (j,k,l))
    # Positive oriented areas certify that zero lies in the relative
    # interior of the triangle of contact vectors.
    areas = [dot(cross3(j,k),n),dot(cross3(k,l),n),dot(cross3(l,j),n)]
    assert min(areas)>0 or max(areas)<0
    triangle = []
    for u,v in combinations((j,k,l),2):
        a,b = size2(u),dot(u,v)
        w = times(1/(2*(a+b)),plus(u,v))
        assert dot(w,n)==0 and dot(w,u)==dot(w,v)==F(1,2)
        assert all(2*dot(w,t)<=1 for t in (j,k,l))
        triangle.append(w)
    return c,F(147,4)-r2,n,triangle


def tight_gain(P,center,rows,target):
    # Cover the feasible region with triangular prisms. The center line
    # gives strictly legal lower witnesses by approaching each tip.
    c,slack,n,tri = contact_prism(P,center)
    target = F(target)
    D = 10**10
    k = isqrt(D*D*slack//size2(n))
    low,high = F(k-1,D), F(k+1,D)
    assert 0 < low < high and low**2*size2(n) < slack < high**2*size2(n)
    lower = max(fine_gain(P,integral(plus(c,times(t,n))),rows,False) for t in (-low,low))

    @lru_cache(None)
    def gain(u):
        return fine_gain(P,integral(u),rows,True)

    def verify(a,b,depth=0):
        assert depth<14
        assert a*b >= 0
        H = slack - min(a*a,b*b)*size2(n)
        if H < 0:
            return F(0)
        prism = [plus(plus(c,times(t,n)),times(H,v)) for t in (a,b) for v in tri]
        diam2 = max(sep(u,v) for u,v in combinations(prism,2))
        value = max(map(gain,prism))*(1+diam2/98)
        if value < target:
            return value
        mid = (a+b)/2
        return max(verify(a,mid,depth+1),verify(mid,b,depth+1))

    upper = max(verify(-high,F(0)),verify(F(0),high))
    assert lower < upper < target
    return lower,upper,gain.cache_info().currsize


def rectangles(P,b,rows,M,cutoff,depth=0):
    # This optional local refinement covers the FULL box even if some
    # positions of the center do not give a feasible pattern.
    result = nearby_inverse(P,b,rows,M,F(1415,1000),1)
    assert result is not None
    if result[0] < cutoff:
        return result[0]
    assert depth < 5
    def box(bits):
        return tuple(tuple(2*a+(h+t)*(z-a) for a,z,t in zip(*b,bits)) for h in range(2))
    return max(rectangles(P,box(bits),rows,2*M,cutoff,depth+1)
               for bits in product(range(2),repeat=3))


def sharp(T,M,rows,blocks,threshold):
    hard = set()
    regular = F(0)
    splits = 0
    for P,bbox in T.items():
        result = nearby_inverse(P,bbox,rows,M,F(1415,1000),1)
        if result is None:
            splits += 1
            for Q in split_triangle(P):
                regular = max(regular,rectangles(Q,bbox,rows,M,F(35)))
        elif result[0] < 35:
            regular = max(regular,result[0])
        else:
            assert len(P) == 22
            hard.add(canonical(P))
            # The prism requires ALL 22 points in the ball. A strict subset
            # can fit outside that prism. Cover all such subsets by checking
            # one-column deletions on the whole original bounding box.
            for j in range(len(P)):
                regular = max(regular,rectangles(P[:j]+P[j+1:],bbox,rows,M,F(3547,100)))
    assert regular < F(3547,100) and len(hard)==6
    tips = [tight_gain(P,blocks[P],rows,threshold) for P in sorted(hard)]
    lower = max(x[0] for x in tips)
    upper = max(x[1] for x in tips)
    assert regular < lower < upper < threshold
    print('  excluded triangles:',splits,'hard square systems:',len(hard),
          'other systems below 35.47',flush=True)
    return lower,upper


def common_witness():
    # A small matched check of the two lower bounds at the SAME frequencies.
    d,h = 100000,(-520872,-108668,-131138)
    assert max(map(abs,h))<6*d

    def slack(p):
        return 147*d*d - 4*sum((x*d+u)**2 for x,u in zip(p,h))

    P = [p for p in product(range(-14,15),repeat=3)
         if p[0]%7==p[1]%7==p[2]%7 and slack(p)>0]
    assert len(P)==22 and min(map(slack,P))==201392
    for L,lower,upper in [((0,0,0),3547963,3547965),((0,0,1),3547464,3547466)]:
        rows = cartesian((0,1,4),L)
        a,b = (fine_gain(P,(d,h),rows,test) for test in (False,True))
        assert F(lower,100000)<a<=b<F(upper,100000)
    print('Matched 22-frequency witness passed for both schedules.')


def main():
    phases()
    phases(HIGH,HIGH_PHASE)
    common_witness()
    m = 16
    A = patterns(FULL)
    T = cover(FULL,m)
    G,R,extra = bound_all(T,scheme('full'),m,2,1)
    assert witnesses(A,scheme('full')) > 17 and G < 25
    print('25 Cartesian rows: 17 < worst inverse gain < 25',flush=True)
    A = patterns(DIAG)
    T = cover(DIAG,m)
    G,R,extra = bound_all(T,scheme('directional'),m,3,2)
    assert witnesses(A,scheme('directional')) > 39 and G < 50
    print('22 directional rows: 39 < worst inverse gain < 50',flush=True)
    reps = {representative(g,l) for g in combinations(range(7),3)
            for l in product(g,repeat=3) if prediction(g,l)}
    assert len(reps) == 16
    finalists = {(0,0,0):(35479,35481),(0,0,1):(35474,35476)}
    for g,l in sorted(reps):
        rows = cartesian(g,l)
        if g==(0,1,4) and l in finalists:
            continue
        z = witnesses(A,rows)
        assert z > 53
        if g==(0,1,2) and l==(0,0,2):
            assert z > 6700
        print('  gradient',g,'omissions',l,'inverse gain above',z.numerator//z.denominator)
    for L,(lo,hi) in finalists.items():
        rows = cartesian((0,1,4),L)
        a,b = sharp(T,m,rows,A,F(hi,1000))
        assert F(lo,1000) < a < b < F(hi,1000)
        print('  omissions',L,'gain strictly between',lo,'and',hi,'in thousandths')
    print('Unique Cartesian winner up to label translations, reflection, and axis permutation:')
    print('G=(0,1,4), mixed xy and xz at 1,4 and yz at 0,4.')


if __name__ == '__main__':
    main()
