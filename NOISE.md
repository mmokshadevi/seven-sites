# Which arrangement handles noise best?

This note gives the proof behind [the noise verifier](verify_noise.py). Read [the schedule classification](SEVEN.md) first for the geometry and the meaning of a label. All inequalities in the table are strict.

| Measurements per period | Schedule | Worst inverse gain |
|---|---|---:|
| 25 | Full Hessian at 0, slopes at 0,1,2,4, generator (1,2,3) | between 17 and 25 |
| 22 | Three mixed entries at 1,4, slopes at 0,1,4 | between 35.479 and 35.481 |
| 22 | As above, moving the $yz$ entry from 1 to 0 | **between 35.474 and 35.476** |
| 22 | Any of the other 14 working Cartesian symmetry classes | greater than 53 |
| 22 | Slopes at 0,1,2 with omissions 0,0,2 | greater than 6,700 |
| 22 | Two specified directional curvatures at each of 0,2,4 | between 39 and 50 |

All rows include every height. All the 22-reading rows use generator $(1,1,1)$. Omissions list the slope label that skips each of $xy,xz,yz$, respectively. The 6,700 example belongs to the preceding group of 14. The last row uses the six directions in [SEVEN.md](SEVEN.md).

The winner is unique up to translation and reversal of the labels and permutations of the axes in the 945-schedule Cartesian comparison. A signed permutation takes care of equivalent lattice directions. This conclusion concerns these particular rows and the normalization below. In practice the tiny gap between the two best arrangements might matter less than convenience. The simpler rule is the one formalized in Lean.

## 1. The metric

Let $\zeta=\exp(2\pi i/7)$. Write a frequency group as $(v+t)/7$, with integer $v$ congruent to $k g$ modulo seven, and $t$ a common real translation. A row at label $r$ has entries

$$
A_{r,v}=\zeta^{r v_1}\,m((v+t)/7),
$$

where $m$ is 1, a coordinate, a product of two coordinates, or $(u\cdot w)^2/\|u\|^2$ for a directional reading at frequency $w$. The first component of both displayed generators is 1. A phase common to a row has been removed. The normalized physical derivatives use $D_j=(2\pi i)^{-1}\partial_j$. Every recorded channel counts once, including a mixed entry. The matrix used to measure amplification is $A/\sqrt7$, the factor obtained from Parseval on the seven labels.

The gain is the supremum of $\sqrt7/\sigma_{\min}(A)$ over all nonempty legal blocks, with the smallest singular value taken on the column space of inputs, i.e. $\min_{\|x\|=1}\|Ax\|$. Fewer columns cannot worsen the bound. Strictly feasible constellations persist on an open set. Hence the same supremum applies to the square-integrable problem. A real field can include a conjugate copy of a worst block and of its perturbation at the opposite frequencies. If the two groups coincide, approach them by arbitrarily small displacements first.

This is a norm of the inverse on consistent data, equivalently of the least-squares decoder on arbitrary additive noise. It is different from the condition number of one block and from the smaller envelope problem with exact slopes. Physical units, statistical error models and channel prices can all change the comparison.

## 2. First cover the continuum

A common shift by a vector congruent to $k g$ changes the integer indexing and contributes unit row phases. A fundamental box for $t$ is $[-1/2,1/2)\times[-7/2,7/2)^2$. Subdivide it into $49\cdot16^3$ closed cubes of side $1/16$, allowing overlaps at the edges.

For each cube keep every $v$ whose minimum squared distance from $-t$ somewhere in the cube is less than $147/4$. The distance separates by coordinates and is an integer test after multiplying coordinates by 16. Coordinates of $v$ outside $[-10,10]$ are impossible. The candidate set may include points that cannot occur together. If two points have squared distance at least 147, split into the two sets obtained by dropping one or the other. Continue until every pair is compatible. Store a bounding box for the union of cubes producing the same set. All these operations can only enlarge the collection of systems to be bounded.

In 20 of the resulting sets for the mixed schedules the test needs one further exclusion. They contain a triangle with squared side lengths $66,125,131$. Its minimum enclosing radius squared is $7205/196$, only $1/98$ above the cutoff squared in these units. The program directly tests the inequality with integer weights. For nonnegative weights $w_i$ of positive sum $W$ and any center $o$,

$$
\sum_{i<j} w_i w_j |p_i-p_j|^2
=W\sum_i w_i |p_i-o|^2-\left|\sum_i w_i(p_i-o)\right|^2.
$$

A left side at least $147 W^2/4$ excludes simultaneous strict inclusion. The verifier then covers all three possible deletions. The full noise argument needs no assumption that a computer-generated list contains every possible spectrum.

## 3. From an approximate inverse to a proof

A scale $S=10^7$ is used in the coarse test and $10^{10}$ in the fine test. First enclose the real and imaginary parts of the seventh roots to within $1/S$ of the tabulated integers divided by $S$. To check the table, $x=2\cos(2\pi/7)$ is in $(1,2)$ and satisfies $x^3+x^2-2x-1=0$. The polynomial is increasing there. Rational endpoint tests, the double and triple angle identities, and the signs of the sines give the needed enclosures. The polynomial identity follows by pairing opposite powers in the sum of all seventh roots.

At a rational center, all multipliers are rational. Each has magnitude at most 2 in the calculation, checked before rounding. Let $X$ be the resulting complex integer matrix, with real and imaginary components rounded separately. The per-entry error in $X/S$ is at most $2.5\sqrt2/S<4/S$. The Frobenius norm then gives $\|A-X/S\|\le100/S$, since neither dimension exceeds 25.

Numerical linear algebra proposes a complex integer left inverse $B$ in the same scale. Let $b\ge\|B\|$ and

$$
e\ \ge\ \|S^2 I-BX\|_F + 100 b,\qquad e<S^2.
$$

Then $\|I-(B/S)A\|\le e/S^2$. The geometric series for the inverse gives the following normalized gain bound at the center.

$$
\operatorname{gain}\le \frac{\sqrt7\,S b}{S^2-e}.
$$

The coarse check takes $b$ by rounding up $(\sum_{i,j}|(BB^*)_{ij}|^2)^{1/4}$. It also verifies bounds before each fixed-width integer matrix product to prevent overflow. Larger squares and all fine tests use arbitrary-precision integers. Floating point chooses witnesses only.

For a **lower** bound take a nonzero complex integer vector $u$ proposed by the smallest right singular vector. At a strictly legal constellation the gain is at least

$$
\frac{\sqrt7\,S\|u\|}{\|Xu\|+100\|u\|}.
$$

The verifier rounds numerator square roots down and denominator square roots up. This gives a witness above 53 in every nonfinalist working class.

## 4. Every position in a box

Under a frequency shift $\delta$ in cycles per step, the rows at each label transform by a triangular matrix $S_\delta$. Height stays fixed, slopes gain $\delta$ times the height, and a mixed entry gains

$$
\delta_i G_j+\delta_j G_i+\delta_i\delta_j E,
$$

where $E$ denotes the **height** and $G$ the first moments at that label. A normalized directional row along a unit vector $u$ gains $2(u\cdot\delta)(u\cdot G)+(u\cdot\delta)^2 E$. All required lower rows are present. The inverse transformation is $S_{-\delta}$.

Write $d=\|\delta\|$. In the mixed case the map from the gradient into the second-order entries has norm at most $\sqrt2 d$, by applying $(a+b)^2\le2(a^2+b^2)$ to each pair in absolute value. With the full Hessian it is at most $2d$ by the Frobenius norm. With two directional entries it is at most $2\sqrt2 d$. The map from height into slopes has norm at most $d$ and acts between different orthogonal summands, so the first-order contribution uses the larger of the two bounds. The quadratic contribution is bounded by $d^2$ for the Cartesian schedules and $\sqrt2 d^2$ for the directional one.

The script therefore multiplies the center bound by $1+\alpha d+\beta d^2$, taking $(\alpha,\beta)=(1.415,1),(2,1),(3,2)$ respectively for the mixed, full and directional cases. Use the box half-diagonal divided by seven for $d$, with outward rounding. This proves the bounds in the first and last rows of the table.

## 5. Separate the two close schedules

The remaining candidates have gradient labels $0,1,4$ and omissions $0,0,0$ or $0,0,1$. For each of them the coarse test leaves six square systems up to translation and inversion requiring finer work. **We first check every one-column deletion of each difficult system over its whole bounding box.** Where necessary the verifier subdivides that box. These checks cover every proper subset, even when the discarded points would lie outside the ball. All remaining systems except the full difficult squares have gains below 35.47.

Translating the integer constellation and compensating the center leaves the frequencies unchanged and multiplies rows by phases. Simultaneous inversion of the points and center conjugates the matrix and flips the signs of odd rows. These operations preserve singular values.

### The feasible shifts lie in six-vertex prisms

For each remaining square system the script finds a rational shift $c$ at which exactly three farthest points $p_i+c=z_i$ have the same squared length $\rho^2<147/4$. The shift uses the units of $v$, before division by seven. The triangle of these vectors contains zero in its relative interior, certified by signed areas. Let $n$ be an integer normal to its plane and let $\Delta=147/4-\rho^2$.

Write the new shift as $c+tn+w$, with $w\perp n$. For the three contacts to remain allowed we need

$$
2z_i\cdot w < \Delta-t^2|n|^2-|w|^2,\qquad i=1,2,3.
$$

A positive weighted average annihilates the left side, so $|t|<\sqrt\Delta/|n|$. On a same-sign subinterval $[a,b]$ of this range put $H=\Delta-\min(a^2,b^2)|n|^2$. The vector $w$ lies in $H$ times the triangle defined in the plane by $2z_i\cdot w\le1$. The vertices of this last triangle are

$$
\frac{z_i+z_j}{2(\rho^2+z_i\cdot z_j)},\qquad i<j.
$$

This follows by solving two equality constraints, and the script checks the third one. Therefore the feasible set on the interval lies in a triangular prism. Its six vertices are rational when the endpoints are rational. Intervals use outward-rounded endpoints for coverage. For the lower witnesses we take $w=0$, approach the two tips from the inside and check all columns strictly.

### Why checking the six vertices suffices with a small correction

For the fixed square system set $L(y)=\sqrt7\,A(y)^{-1}$ at shift $y$ in the unscaled coordinates. Since $A(y)=S_{(y-y_0)/7} A(y_0)$ the inverse exists for every shift once it exists at a single vertex. Vertices outside the actual ball cutout are allowed for this upper bound. Let $y=\sum_j\lambda_j y_j$ be a convex combination of vertices, with $M=\max_j\|L(y_j)\|$. Expand

$$
L(y_j)=L(y) S_{(y-y_j)/7}.
$$

In the weighted sum the linear terms cancel. The quadratic part of the shear maps heights into the mixed rows alone. On vectors supported only in those rows the shear is the identity, so the restriction of $L(y)$ there agrees with that of **every** $L(y_j)$ and has norm at most $M$. Consequently

$$
\|L(y)\|\le M\left(1+\frac{\sum_j\lambda_j|y-y_j|^2}{49}\right)
\le M(1+\operatorname{diam}^2/98).
$$

The last step uses $\sum_j\lambda_j|y-y_j|^2=\tfrac12\sum_{j,k}\lambda_j\lambda_k|y_j-y_k|^2$. The verifier bisects an interval whenever this upper estimate has not yet separated the schedules.

### Sharpen the operator norm bound at a vertex

The fourth-power estimate from section 3 is too loose here. For $G=BB^*$ and a trial complex integer vector $u\ne0$, compute the rational numbers

$$
r=\frac{\langle Gu,u\rangle}{\|u\|^2},\qquad
v=\frac{\|Gu\|^2}{\|u\|^2}-r^2,\qquad T=\operatorname{tr}G.
$$

Check $2r>T$. The largest eigenvalue $\lambda_1$ is at least $r$, so every other eigenvalue is at most $T-r$. Thus $(\lambda_1 I-G)((T-r)I-G)$ is positive semidefinite. Evaluating it on $u$ yields

$$
\|B\|^2=\lambda_1\le r+\frac{v}{2r-T}.
$$

This is a form of the Rayleigh quotient residual bound. The script rounds its square root up and applies the same inverse-residual inequality as before. Both final intervals separate strictly.

## A small matched check

For a single independently specified instance, take $d=100000$, $h=(-520872,-108668,-131138)$ and all integer $p$ with congruent coordinates modulo seven and $4|dp+h|^2<147d^2$. The frequencies are $(dp+h)/(7d)$. Exactly 22 points qualify. The smallest integer slack is 201392. The verifier checks the gain of both arrangements at **these same frequencies**. The simpler rule is between 35.47963 and 35.47965. The winner is between 35.47464 and 35.47466. This one calculation gives lower witnesses, while the global upper bounds require the covering argument above.

## Reading the result

The optimum is for the worst Euclidean amplification of the normalized rows over the entire open frequency ball. It should not be inferred from a particular finite simulation. For example, on a cube of side 7 the simpler arrangement has a slightly smaller observed maximum gain than the asymptotic winner. The [synthetic reconstruction data](results/reconstruction.csv) include both observations.
