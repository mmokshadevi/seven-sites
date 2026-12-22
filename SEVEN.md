# Why twenty-two readings are enough, and why twenty-one fail

The phase of a plane wave of frequency $w$ at $x$ is $e(w\cdot x)$ with $e(t)=\exp(2\pi i t)$. Suppose $|w|^2<3/4$ in cycles per grid step. We consider finite sums of such waves, and separately the Paley-Wiener space of square-integrable fields with Fourier transform zero almost everywhere outside the ball. A single sinusoid is in the first class only.

## 1. Two kinds of sensor

For a nonzero triple $g$ modulo 7 label each lattice point $n$ by $g\cdot n\bmod 7$. The seven classes fill space. A sensor applied on one class gives one scalar per period, irrespective of how a fundamental region is drawn.

| Purchase rule | Generator | Gradient | Curvature | Total with seven heights |
|---|---|---|---|---:|
| Full Hessians at gradient sites | $(1,2,3)$ | $0,1,2,4$ | All six at 0 | 25 |
| Selected Cartesian entries at gradient sites | $(1,1,1)$ | $0,1,4$ | $xy,xz,yz$ at 1 and 4 | 22 |
| Least worst-case amplification within the 945 schedules below | $(1,1,1)$ | $0,1,4$ | $xy,xz$ at 1 and 4, $yz$ at 0 and 4 | 22 |

A gradient contributes three components. All three rows of this table are stable on the indicated square-integrable space. The first two uniqueness results for finite sums are formalized in [Lean](PROOFS.md). For exact verification of all the finite classifications below, run [verify_seven.py](verify_seven.py). The [noise proof](NOISE.md) gives certified gain comparisons.

## 2. What a repeated measurement sees

The period lattice is $L=\{n:g\cdot n=0\bmod 7\}$. Every index-seven sublattice of the integer lattice has this form. Its quotient is a group of order seven, so any isomorphism to the additive group of residues produces the three coefficients by looking at the coordinate generators. The six nonzero scalar multiples give the same kernel.

Two frequencies have equal phase on $L$ precisely when their difference modulo the integer lattice is a multiple of $g/7$. To see this, the phase ratio descends to a character on the seven-element quotient. That character has the form $r\mapsto e(kr/7)$. On a label $r$, the relative phase is therefore $\zeta^{kr}$ for $\zeta=e(1/7)$.

Frequencies split into groups with the same period character. For finite sums one can isolate a group by averaging on large translated boxes of a basis of $L$, or by translated differences as in the Lean proof. For the square-integrable problem this is ordinary Fourier series on the reciprocal torus of $L$. Periodizing each measured Fourier multiplier over reciprocal translates gives exactly these finite systems almost everywhere. Bounded spectral support makes the periodizations finite. Parseval then integrates their squared norms with a common normalization.

Any fixed list of $m$ scalar linear measurements repeated by translations of $L$ gives at most $m$ equations on a group. This holds for arbitrary linear readings defined on the waves, including nonlocal ones. The same dimension argument for a positive-volume family of groups applies to bounded translation-sampled channels on the square-integrable space, with measurable fiber rows. For the latter statement one may select a measurable null vector by pivoting on a fixed rank stratum. A conjugate copy on a reflected frequency patch gives real examples for real sensors.

## 3. Sharp lower bounds

For each generator below, start at $\theta$, add $kg/7$ for $0\le k<7$, and reduce each coordinate to a residue $s/28$ with $0\le s<28$. Try $s$ and $s-28$ on each axis. A triple of integer numerators qualifies when its sum of squares is below $588$.

| Generator type | $28\theta$ | Simultaneous frequencies | Distinct kernels of this type |
|---|---|---:|---:|
| $(1,0,0)$ | $(0,10,14)$ | 28 | 3 |
| $(1,1,0)$ | $(2,14,14)$ | 26 | 6 |
| $(1,2,0)$ | $(0,0,12)$ | 24 | 12 |
| $(1,1,1)$ | $(0,14,14)$ | 22 | 4 |
| $(1,1,2)$ | $(1,1,22)$ | 23 | 12 |
| $(1,1,3)$ | $(1,1,21)$ | 23 | 12 |
| $(1,2,3)$ | $(2,14,18)$ | 25 | 8 |

Signed permutations and multiplication of $g$ by units modulo seven exhaust all $(7^3-1)/6=57$ kernels. The table gives lower witnesses. No maximality of the displayed counts for the other five generator types is needed. The witnesses persist on small open neighborhoods because all inequalities are strict.

Thus **22 is necessary for every index-seven lattice**, even for arbitrary fixed repeated scalar linear readings. Only the body-diagonal type can attain it. Lean checks the lower bound directly for all 342 nonzero triples.

### Why the full-Hessian price is different

With no Hessians, a four-wave square survives. With at least two Hessian labels, the nesting rule already costs $7+2(3+6)=25$. Suppose we have only one. Take the mixed pair $i,j$ and the open envelope region

$$
E_{ij}=\{u:(1/2+|u_i|)^2+(1/2+|u_j|)^2+u_k^2<3/4\}.
$$

Multiplying a wave with frequency in $E_{ij}$ by $\sin(\pi x_i)\sin(\pi x_j)$ gives a field inside the cutoff with only its $ij$ entry possibly nonzero on the grid. Two frequencies in the envelope differing by a reciprocal shift can cancel on the single Hessian label. Such a difference $d$ is possible exactly when $|d|^2+2(|d_i|+|d_j|)<1$, by symmetry and convexity of $E_{ij}$.

If a generator coordinate is zero, scale a nonzero one to 1 and pair it with the zero. In centered numerators the three magnitudes are $0,1,\le3$, giving at most $(10+14)/49<1$. If two nonzero magnitudes coincide, scale them both to magnitude 1. Pairing these gives at most $(11+28)/49<1$. Hence a successful single Hessian forces magnitudes $1,2,3$, bringing us back to the 25-column witness. The matching construction is proved in the [illustrated note](Seven-sites.pdf) and in Lean.

## 4. A finite check for uncountably many origins

For either displayed generator let $\Lambda_g$ be the integer vectors congruent to $kg$ modulo seven. A group is specified by a real shift $t$. Its allowed frequencies are $(v+t)/7$ with $v\in\Lambda_g$ and $4|v+t|^2<147$. A column for $v$ has entries

$$
\zeta^{r v_1}\,m((v+t)/7)
$$

after removing row phases. Here $m$ is constant, linear, or the chosen quadratic monomial. Translating every frequency by the same amount adds multiples of the height to the gradient. It adds a combination of the available height and slopes to each quadratic row. These triangular row operations are invertible. Thus the rank is independent of the common shift. Dropping nonzero row scales leaves integer multipliers $1,v_i,v_iv_j$.

Here are two independent ways to certify coverage.

### Minimum enclosing balls in Python

1. Subtract the lexicographically least vector of a nonempty allowed set. The result lies in $\Lambda_g$, contains zero, and every vector is lexicographically nonnegative with squared length below 147.
2. Enclose this finite set in a smallest closed ball. The center is in the convex hull of its contact points, since otherwise moving toward that hull would shrink the radius. A minimal convex representation has strictly positive weights on at most four affinely independent points. The radius is strictly below $\sqrt{147}/2$ since the original finite set fits inside an open ball of that radius.
3. Enumerate these possible contact sets of sizes one through four. For differences $u_i$ from one contact, the circumcenter relative to that contact is $\sum_i w_i u_i$, with $2\sum_i(u_j\cdot u_i)w_i=|u_j|^2$. Solve by integer determinants. Retain the origin in the test. At every successful center take all points of the open ball, including negative vectors. The original set is contained in the result.
4. Identify translates and central inversions. Translation changes the matrix by row phases and the previous triangular operations. Inversion conjugates phases and changes signs of odd rows. Remove subsets of larger patterns. Full column rank is inherited by every subset.

| Generator | Candidate centers | Reduced patterns | Maximal patterns by size |
|---|---:|---:|---|
| $(1,1,1)$ | 7,365 | 366 | 3 of 19, 18 of 20, 36 of 21, 22 of 22 |
| $(1,2,3)$ | 4,768 | 303 | 4 of 19, 6 of 20, 15 of 21, 6 of 22, 3 of 23, 1 of 25 |

The centers need not describe the original shift. They cover possible column sets, which is enough for rank. Since the origin can be chosen in a bounded fundamental region, the triangular row operations have uniformly bounded norms and inverse norms. Finitely many full-rank systems then give a uniform lower bound.

### A checked case split in Lean

The proof for the simpler 22 rule uses the same integer geometry but verifies completeness separately. Among occupied frequencies in a group take one minimizing $10000x+100y+z$. Subtract it and multiply by seven. The 82 possible relative vectors include zero. The order agrees with lexicographic order in the required bounded range.

The checked tree either branches on membership, removes a vector using a weighted squared-distance contradiction, or finishes at a subset of a certified matrix. Each of the 3,666 removals has its own check. There are 914 questions and 915 leaves. The 406 matrices used as containers have explicit left inverses modulo 29 at $\zeta\mapsto7$. Lean proves the transfer back to complex rank. This argument needs neither the correctness of the Python minimum-ball implementation nor the assertion that the 79 maximal shapes form a complete list.

## 5. The 945 schedules

Suppose heights are mandatory, gradients are bought whole and individual Cartesian Hessian entries can be bought at gradient sites. Fix the only possible 22-row generator type, represented by $g=(1,1,1)$.

* Every mixed pair must be read at least twice. For that pair take two envelope frequencies $\pm(1,1,1)/14$. After multiplying by the sine factors above, the largest squared radius is $129/196<3/4$. The two carriers differ by $g/7$, so one mixed label admits cancellation. All other sampled channels vanish identically.
* Two gradient labels $r,s$ fail even with **complete** Hessians at both. Put $u=(x+y+z)/7$ and use

$$
\sin(\pi(y-z))\,\sin^2(\pi(u-r/7))\,\sin^2(\pi(u-s/7)).
$$

The first factor kills every height. At the two selected labels the vanishing order is at least three, killing all derivatives through order two. The two carrier directions are orthogonal, so the largest squared frequency is $1/2+12/49<3/4$. The same example covers fewer labels by adding unused ones.

It follows that 22 requires exactly three gradient labels $A$ and exactly two readings of each of the three mixed entries. There is no budget left for diagonal entries. The number of schedules is $\binom73 3^3=945$. Specify the omitted label of each mixed pair inside $A$.

**Classification.** If the three labels form an arithmetic progression modulo seven, all three mixed entries must be measured at its middle label. This condition is sufficient. When there is no such progression, every placement of the three omissions succeeds. The midpoint is unique when it exists, since it solves $3r=\sum_{a\in A}a\bmod 7$.

The proof is finite. Translation, common reversal of the labels and permutations of the three axes reduce the cases to 28 representatives. The three pairs are freely permuted by axis permutations. The verifier checks the stated rule on each schedule as well as equality of predictions within a symmetry class.

* For each predicted success the 79 maximal patterns have independent columns modulo the prime 65521 with seventh root 5862. A nonzero specialized minor gives a nonzero complex minor, since evaluation factors through $\mathbb Z[X]/(1+X+\cdots+X^6)$.
* A modular zero alone cannot prove failure. For each predicted failure the program finds a legal 22-column square with identically vanishing determinant at primitive seventh roots. Reduce that determinant modulo $X^7-1$. Its seven integer coefficients have magnitude at most $22!\,12^{21}$ by expansion, since the total derivative order is 21. At primes $p=1\bmod 7$, vanishing at all six primitive roots forces all seven coefficients to agree modulo $p$. The product of the distinct primes tested exceeds twice the coefficient bound. Hence all seven coefficients agree over the integers and the complex determinant is zero. Strict feasibility gives an open set of failures.

There are 21 progressions and 14 other triples. The count is $21\cdot 2^3 + 14\cdot 3^3 = 546$ successes, leaving 399 failures. The 28 symmetry classes split into 16 working and 12 failing classes.

### A different way to spend the same 22 readings

If directional curvatures can be measured directly, record all heights and take a gradient plus two directional second derivatives on each listed label. Each listed vector is normalized to unit length.

| Label | First direction | Second direction |
|---|---|---|
| 0 | $(1,0,2)$ | $(2,-1,-2)$ |
| 2 | $(0,2,1)$ | $(-1,-2,2)$ |
| 4 | $(2,1,0)$ | $(-2,2,-1)$ |

The verifier checks full rank on the same 79 patterns. For this example and the two main illustrated schedules it uses two prime specializations. This design is outside the 945 Cartesian schedules.

## 6. A small-period trap

The lower bounds concern the entire class of frequencies in the open ball. Restricting to a specified finite periodic cube can remove the obstruction.

For $(1,2,3)$ and a cube of side exactly 7, the 49 groups have sizes 13, 17, 19, 20 and 22 with multiplicities 2, 6, 27, 12 and 2. Every choice of three gradient labels including the full-Hessian site works, as verified by exact modular rank. The fixed-lattice minimum on that cube is 22.

For every compatible integer side $N=7t$ with $t\ge2$ the same lattice requires 25. For even $t$ the witness $(1,7,9)/14$ is already on the grid. For odd $t\ge3$, round the origin to the nearest frequency grid point and shift the entire group by that same displacement. Its length is at most $\sqrt3/(2N)\le\sqrt3/42$. All 25 waves persist because their largest radius was $\sqrt{131}/14$ and the slack to $\sqrt3/2$ exceeds $\sqrt3/42$.

The diagonal-lattice rule works on every compatible cube. Its infinite-class lower bound should likewise not be read as a separate minimum claim for each finite cube.
