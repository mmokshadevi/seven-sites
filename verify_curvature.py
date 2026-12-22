#!/usr/bin/env python3
"""Exact checks for the 25-reading rule and the sparse Hessian schedules.

Python 3.10+ standard library only.  No input files or network.
  python verify_curvature.py           # cell counts, examples, sharp 1 and 2, noise bounds
  python verify_curvature.py --full    # also all obstructions for 3 and 4 cosets
  python verify_curvature.py --noise   # also certify the 3/36 choice of offsets
Uses ordinary integers and rational arithmetic. Decimal values are for display only.
The analytic reduction, including why the search is finite, is in the accompanying note.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import gcd, factorial

if not __debug__:
    raise SystemExit("Run without -O. This verifier uses assertions.")
AXES=((0,1,2),(0,2,1),(1,2,0))
ORIGIN=(0,0,0)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def determinant(a):
    if len(a)==1:return a[0][0]
    if len(a)==2:return a[0][0]*a[1][1]-a[1][0]*a[0][1]
    (x,y,z),(a,b,c),(r,s,t)=a
    return x*(b*t-c*s)+y*(c*r-a*t)+z*(a*s-b*r)

# Every finite-index sublattice has a unique triangular integer basis
# (a,0,0),(b,c,0),(d,e,f) in these ranges. Generate its reciprocal group
# in integer numerators modulo N. No floating point geometry.
def all_groups(N):
    for a in range(1,N+1):
        if N%a:continue
        for c in range(1,N//a+1):
            if N%(a*c):continue
            f=N//(a*c)
            for b,d,e in product(range(a),range(a),range(c)):
                G=tuple(sorted((i*c*f, (a*j-b*i)*f%N,
                                 (a*c*k-d*c*i-e*(a*j-b*i))%N)
                      for i,j,k in product(range(a),range(c),range(f))))
                assert len(set(G))==N and G[0]==ORIGIN
                yield G
def equivalence_class(G):
    N=len(G)
    # Overall inversion already fixes G, so only two coordinate signs are needed.
    for i,j,k in permutations(range(3)):
        for s,t in product((1,-1),repeat=2):
            yield tuple(sorted((p[i],s*p[j]%N,t*p[k]%N) for p in G))
def representatives(N):
    seen=set();count=0
    for G in all_groups(N):
        count+=1
        if G in seen:continue
        orbit=set(equivalence_class(G))
        assert not seen.intersection(orbit)
        seen.update(orbit)
        yield G,len(orbit)
    assert len(seen)==count
    assert count==sum(a*a*c for a in range(1,N+1) for c in range(1,N//a+1) if N%(a*c)==0)
def cyclic(N,v):
    G=tuple(tuple(j*x%N for x in v) for j in range(N))
    assert len(set(G))==N and G[0]==ORIGIN
    return G

# E = {(x,y,z): (1/2+|x|)^2+(1/2+|y|)^2+z^2 < 3/4}.
# The first two axes below denote the mixed derivative; permute for other pairs.
def possible(p,q,N):
    x=abs(p[0]-q[0]);y=abs(p[1]-q[1]);z=p[2]-q[2]
    return x*x+y*y+z*z+2*N*(x+y)<N*N  # (p-q)/N in E-E = 2E
def lifted_neighbours(G,pi):
    N=len(G)
    for v in G[1:]:
        a,b,c=[v[i] for i in pi]
        a=a if a<=N//2 else a-N
        b=b if b<=N//2 else b-N
        # The first two half-widths of 2E are sqrt(2)-1 < 1/2.
        # The last is 1. Both possible representatives must be checked.
        for z in (c,c-N):
            x=(a,b,z)
            if possible(x,ORIGIN,N):yield x
def extend(T,k,N):
    # All lifts other than the fixed origin must be mutually compatible.
    for j,u in enumerate(T):
        if len(T)-j<k:return
        if k==1:yield (u,);continue
        rest=[v for v in T[j+1:] if possible(u,v,N)]
        if len(rest)<k-1:continue
        for part in extend(rest,k-1,N):yield (u,)+part
def fits(Q,N,c,d):
    # Candidate common center c/d, expressed in units of 1/N.
    for x,y,z in Q:
        if ((N*d+2*abs(x*d-c[0]))**2+(N*d+2*abs(y*d-c[1]))**2+
                (2*(z*d-c[2]))**2 >= 3*(N*d)**2):
            return False
    return True
def canonical(Q):
    # Translation, independent sign changes, and exchange of the first two axes.
    return min(tuple(sorted((a*(p[i]-v[i]),b*(p[j]-v[j]),c*(p[2]-v[2])) for p in Q))
               for v in Q for i,j in [(0,1),(1,0)] for a,b,c in product([1,-1],repeat=3))
@lru_cache(maxsize=32000)
def exact_fit(Q,N):
    # Q/N fits a translate of E iff the following 4|Q| points fit
    # inside an open Euclidean ball of squared radius 3 N^2.
    pts=[(2*x+a*N,2*y+b*N,2*z) for x,y,z in Q for a,b in product([1,-1],repeat=2)]
    for m in (2,3,4):
        for S in combinations(pts,m):
            first=S[0]
            rays=[tuple(v-u for u,v in zip(first,p)) for p in S[1:]]
            A=[[2*dot(u,v) for u in rays] for v in rays]
            D=determinant(A)
            if D<=0:continue
            B=[dot(r,r) for r in rays]
            # A is symmetric, so row replacement is Cramer's rule here.
            w=[determinant(A[:i]+[B]+A[i+1:]) for i in range(m-1)]
            w=[D-sum(w)]+w
            if min(w)<0:continue
            center=tuple(sum(u*v for u,v in zip(col,w)) for col in zip(*S))
            def sq(p):return sum((D*u-v)**2 for u,v in zip(p,center))
            R2=sq(first)
            assert all(sq(p)==R2 for p in S)
            if R2>=3*(N*D)**2:
                # The weighted mean squared distance to any center is at least R2/D^2.
                return False
            if fits(Q,N,center,2*D):return True
    raise AssertionError(('no enclosing-ball certificate',Q,N))
def collision(Q,N):
    if len(Q)==2:return possible(Q[0],Q[1],N)
    # Quick positive witnesses. Every failed shortcut reaches the exact test.
    box=tuple(min(col)+max(col) for col in zip(*Q))
    if fits(Q,N,box,2):return True
    total=tuple(map(sum,zip(*Q)))
    if fits(Q,N,total,len(Q)):return True
    if fits(Q,N,tuple(2*u+len(Q)*v for u,v in zip(total,box)),4*len(Q)):return True
    for u,v in combinations(Q,2):
        if fits(Q,N,tuple(a+b for a,b in zip(u,v)),2):return True
    return exact_fit(canonical(Q),N)
def overcrowded(G,m):
    N=len(G)
    for pi in AXES:
        T=sorted(lifted_neighbours(G,pi),key=lambda p:dot(p,p)+2*N*(abs(p[0])+abs(p[1])))
        for t in extend(T,m,N):
            if collision((ORIGIN,)+t,N):return True
    return False
def exhaustive(m):
    opt,v={1:(7,(1,2,3)),2:(20,(2,5,8)),3:(36,(1,11,13)),4:(48,(1,12,17))}[m]
    winner=set(equivalence_class(cyclic(opt,v)))
    ncases=norbits=0;ok=[]
    # The analytic volume bound is >1/19, hence N < 19*m.
    for N in range(opt,19*m):
        for G,size in representatives(N):
            ncases+=size;norbits+=1
            if not overcrowded(G,m):
                assert N==opt and G in winner,(m,N,G)
                ok.append(size)
    assert ok==[len(winner)],(ok,len(winner))
    print('m=%d, N=%d..%d: %d lattices, %d orbits, unique optimal period %d; orbit size %d' %
          (m,opt,19*m-1,ncases,norbits,opt,ok[0]),flush=True)

# Exact checks of the seven-site theorem, including all 4-out-of-7 choices
# that contain residue 0. Translation treats any other Hessian site.
def parity(p):
    return -1 if sum(u>v for i,u in enumerate(p) for v in p[i+1:])%2 else 1
def check_seven():
    counts=[]
    for j in range(7):
        a,b,c=[(x+j*k)%14 for x,k in zip((1,7,9),(2,4,6))]
        counts.append(sum(x*x+y*y+z*z<147 for x,y,z in product((a,a-14),(b,b-14),(c,c-14))))
    assert counts==[4,3,4,4,4,3,3] and sum(counts)==25
    # A and k are expressed after a harmless modulation and reindexing.
    # A 5-by-5 minor uses powers omega^(a*k) and the extra derivative row k.
    # For a primitive seventh root, a rational sum vanishes iff its 7 coefficients agree.
    total=0
    for rows in combinations(range(1,7),3):
        R=(0,)+rows
        for col in combinations(range(7),5):
            out=[0]*7
            for p in permutations(range(5)):
                k=sum(R[i]*col[p[i]] for i in range(4))%7
                out[k]+=parity(p)*col[p[4]]
            assert len(set(out))>1
            total+=1
    assert total==420
    assert not overcrowded(cyclic(7,(1,2,3)),1)
    assert all(overcrowded(G,1) for G in all_groups(6))
    print('7-site check: %s modes; %d nonzero confluent minors. Every index-6 lattice fails.'%(counts,total))
def blocks(N,v,m):
    G=cyclic(N,v);assert not overcrowded(G,m)
    numbers={p:i for i,p in enumerate(G)}
    out={(0,)}
    for pi in AXES:
        T=list(lifted_neighbours(G,pi))
        for t in range(1,m):
            for part in extend(T,t,N):
                Q=(ORIGIN,)+part
                if not collision(Q,N):continue
                idx=tuple(numbers[tuple(p[pi.index(i)]%N for i in range(3))] for p in Q)
                assert len(set(idx))==len(idx)
                # Translation and reversal preserve singular values.
                out.add(min(tuple(sorted((j-a)*sign%N for j in idx)) for a in idx for sign in (-1,1)))
    return sorted(out,key=lambda a:(-len(a),a))

# Outward rational enclosures for the real parts of roots of unity.
# Machin identity and alternating series yield the stated rational bounds for pi.
DEC=10**30
PIX=3141592653589793238462643383279
def check_pi():
    def atan(a,n):return sum(F((-1)**k,(2*k+1)*a**(2*k+1)) for k in range(n))
    low=16*atan(5,32)-4*atan(239,33)
    high=16*atan(5,33)-4*atan(239,32)
    assert F(PIX,DEC)<low<high<F(PIX+1,DEC)<F(1571,500)
    assert F(433,250)**2<3
    assert (1-(2-F(433,250))*F(1571,500))/3>F(1,19)
MAG=10**24
@lru_cache(None)
def cos_int(N,h):
    a=F(2*min(h%N,N-h%N)*PIX,N*DEC)
    assert 0<=a<4 and F(4**61,factorial(61))+F(1,DEC)<F(1,MAG)
    t=F(1);s=t
    for i in range(1,31):
        t=-t*a*a/((2*i)*(2*i-1));s+=t
    lo=s*MAG//1
    return lo-1,lo+2
def convolution(X,Y,N):
    t=defaultdict(int)
    for i,x in X.items():
        for j,y in Y.items():t[(i+j)%N]+=x*y
    return t
def positive(N,rows,labels,L,sgn):
    # Leading principal minors of sgn*(A* A - (L/BASE)^2 I) with A normalized.
    m=len(rows);D=BASE**2
    for size in range(1,len(labels)+1):
        if size==1:
            if sgn*(D-L*L)<=0:return False
            continue
        terms=defaultdict(int)
        for perm in permutations(range(size)):
            X={0:parity(perm)*sgn**size}
            for i,j in enumerate(perm):
                if i==j:Y={0:m*(D-L*L)}
                else:
                    Y=defaultdict(int)
                    for a in rows:Y[a*(labels[j]-labels[i])%N]+=D
                X=convolution(X,Y,N)
            for k,val in X.items():terms[k]+=val
        low=high=0
        for k,w in terms.items():
            a,b=cos_int(N,k)
            low+=min(a*w,b*w);high+=max(a*w,b*w)
        if high<0:return False
        assert low>0,('unresolved sign',N,rows,labels,L,sgn,low,high)
    return True
BASE=100000
def certify(N,v,A,L,U,counts):
    combos=blocks(N,v,len(A))
    assert tuple(sum(len(I)==i for I in combos) for i in range(2,len(A)+1))==counts
    def pd(t,s):return all(positive(N,A,I,t,s) for I in combos)
    assert pd(L,1) and not pd(L+1,1)
    assert pd(U+1,-1) and not pd(U,-1)
    print('N=%d, rows=%s: min singular value between %d and %d, max between %d and %d (all / %d)'%
          (N,A,L,L+1,U,U+1,BASE))
    return combos
def deficient(rows,J):
    # For 2 columns use the ratio of two phases. For 3, reduce the
    # determinant in Z[x]/Phi36, Phi36=x^12-x^6+1.
    if len(J)==1:return False
    if len(J)==2:return all((a*(J[1]-J[0]))%36==0 for a in rows)
    c=[0]*36
    for i,j,sign in ((1,2,1),(2,0,1),(0,1,1),(2,1,-1),(0,2,-1),(1,0,-1)):
        c[(rows[1]*J[i]+rows[2]*J[j])%36]+=sign
    for k in range(35,11,-1):
        c[k-6]+=c[k];c[k-12]-=c[k]
    return not any(c[:12])
def best36(Q):
    bad=sum(any(deficient((0,)+s,J) for J in Q) for s in combinations(range(1,36),2))
    assert bad==103
    print('Exactly %d of 595 triples containing residue zero are singular.'%bad)
    # All non-translated triples except those equivalent to (0,3,9)
    # must have a block whose minimum singular value is <=0.38557.
    seen=set();n=0
    for pair in combinations(range(1,36),2):
        A=(0,)+pair
        rep=min(tuple(sorted((i-a)*s%36 for i in A)) for a in A for s in (-1,1))
        if rep in seen:continue
        seen.add(rep)
        if rep==(0,3,9):continue
        assert not all(positive(36,rep,I,38557,1) for I in Q),rep
        n+=1
    assert n==107 and len(seen)==108
    print('Three-phase comparison: %d other triples modulo translation and reflection rejected.'%n)

def slope_positive(A,c,L):
    # Compare min singular value of the centered five-column slope system
    # to L/BASE. The first four rows are 7th-root evaluations. The last row
    # is 2j/7 for j=-2,...,2. Divide every entry by sqrt(7).
    for n in range(1,6):
        terms=defaultdict(int)
        for perm in permutations(range(n)):
            x={0:parity(perm)}
            for i,j in enumerate(perm):
                y=defaultdict(int)
                for a in A:y[a*c*(j-i)%7]+=49*BASE**2
                y[0]+=4*(i-2)*(j-2)*BASE**2
                if i==j:y[0]-=343*L*L
                x=convolution(x,y,7)
            for k,v in x.items():terms[k]+=v
        lower=upper=0
        for k,v in terms.items():
            a,b=cos_int(7,k)
            lower+=min(a*v,b*v);upper+=max(a*v,b*v)
        if upper<0:return False
        assert lower>0
    return True
def slope_choices():
    for tail in combinations(range(1,7),3):
        A=(0,)+tail
        if tail in [(1,2,4),(3,5,6)]:
            for c in [1,4,5]:
                assert slope_positive(A,c,9465)
                assert not slope_positive(A,c,9466)
        else:
            assert any(not slope_positive(A,c,5660) for c in [1,4,5])
    assert F(9465,100000)/F(1161,1000)>F(815,10000)
    print('Slope choice: exactly the quadratic residues or their negatives win the centered worst-axis comparison.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true')
    parser.add_argument('--noise',action='store_true')
    args=parser.parse_args()
    check_pi();check_seven();slope_choices()
    certify(16,(1,3,5),(0,7),66665,124722,(3,))
    certify(20,(2,5,8),(0,3),33014,137513,(5,))
    certify(36,(1,11,13),(0,1,2),1718,168256,(14,7))
    Q=certify(36,(1,11,13),(0,3,9),38557,146935,(14,7))
    certify(48,(1,12,17),(0,4,8,27),35503,142078,(12,20,12))
    if args.noise or args.full:best36(Q)
    for m in range(1,5 if args.full else 3):exhaustive(m)
    print('All requested finite checks passed.')
if __name__=='__main__':main()
