# Can we reach the density limit and still tolerate noise?

There is a price for approaching the limit. **Every fixed tolerance for noise forces a positive gap above the critical density.** This holds even if the measuring sites follow an irregular pattern. We give an explicit, very small gap. Its size is of theoretical interest only.

This is a written proof. The Lean files in this repository have a different scope.

## What was already known

[Ortega-Cerdà, Remark 6.4](https://arxiv.org/pdf/2609.18426#page=21) gives a boundary criterion for nonexistence of exponential Riesz bases. It applies to the scalar envelope below. [Huang, Theorem 1.1](https://arxiv.org/pdf/2612.22017#page=4) relates the frame density at a given stability ratio to the existence of such bases. Together these already give a **qualitative** strict gap for scalar envelope sampling. A weighted exponential Riesz basis would also yield an unweighted one, since its vector norms have two-sided bounds. The boundary of the envelope consists of spherical patches. Two different supporting spheres meet in surface measure zero. A translation matching distinct centers has a coordinate of magnitude one, larger than the width of the envelope in that coordinate. Surface measure therefore meets the zero-overlap criterion.

Our question about **all ten derivative channels together** involves a varying subspace of a ten-dimensional space. Its projection rotates as well as changing rank. Here we give a common proof for this case and the scalar envelope, with a quantitative estimate. It adapts the stationary projection method of [Ortega-Cerdà](https://arxiv.org/abs/2609.18426), the moving sets of [Wan](https://arxiv.org/abs/2609.16674), and especially the column estimate, reconstruction polynomial and defect argument in [Huang, sections 6.2 through 6.5](https://arxiv.org/pdf/2612.22017#page=28). The adaptations are the matrix-valued projection, the control of its varying range by a shear, and a short arc meeting just one sheet of a folded boundary. We give details so that the adaptations can be checked independently.

## Statement

Write $R=\sqrt{3}/2$ and let $B$ be the open ball of radius $R$ in $\mathbb R^3$. Write $\mathbb T^3=\mathbb R^3/\mathbb Z^3$ with Haar measure of mass one. Consider either of the following orthogonal Fourier multiplier projections $P$ on $\ell^2(\mathbb Z^3;\mathbb C^d)$.

* For $d=1$, the multiplier is the indicator of the image in the torus of

$$
E=\{(x,y,z):(1/2+|x|)^2+(1/2+|y|)^2+z^2<3/4\}.
$$

* For $d=10$, the multiplier $P(t)$ projects onto the span of $v(\omega)$ for $\omega\in(t+\mathbb Z^3)\cap B$, where

$$
v(w)=(1,w_1,w_2,w_3,w_1^2,w_2^2,w_3^2,w_1w_2,w_1w_3,w_2w_3)^T.
$$

Put $\nu=\int_{\mathbb T^3}\mathrm{rank}\,P(t)\,dt$. In the scalar case $\nu=|E|$ since the open set fits in a unit cube. In the vector case $\nu=|B|$. Indeed each allowed frequency has at most two choices per coordinate. Index a frequency by the coordinates switched away from the nearest choice to zero. No triple can be switched. Shift the monomials by the nearest frequency. The constant, linear and mixed rows then recover the coefficients of the allowed pairs, singles and empty set in descending order. The columns are independent even with a tie in a coordinate. This also supplies a uniformly bounded inverse on their span. Integrating their number gives $|B|$.

Let $D$ act at each site $n$ by an orthogonal projection $D_n$ on $\mathbb C^d$. Coordinate selection is the intended example. Assume

$$
\|Dy\|\ge c\|y\|\qquad(y\in\mathrm{ran}\,P),\qquad 0<c\le 1.
$$

**Claim.** With $C_L=\{0,\ldots,L-1\}^3$,

$$
\liminf_{L\to\infty}\ \inf_{a\in\mathbb Z^3}
 \frac1{L^3}\sum_{n\in a+C_L}\mathrm{rank}\,D_n
 \ \ge\ \nu+2^{-5000/c}.
$$

Here $c$ compares the retained and complete **sample norms**. For the ten-channel case the derivatives are normalized by one factor $(2\pi i)^{-1}$ per order. A bound relative to the field norm can be converted using the upper bound for the complete sample map. Frame bounds stated for squared norms use $c^2$ here. No claim of sharpness is made for the constant 5000 or for this dependence on $c$.

## 1. Put the excess in a projection

Take increasingly large translated cubes realizing the lower density on the left. Average the translates of the mask over each cube. The space of masks is compact and metrizable, being a countable product of compact sets of finite matrices. A subsequence of the empirical laws converges weakly to a translation-invariant probability law $\mu$. Translation invariance follows since the fraction of a cube affected by a fixed translation tends to zero. For fixed $y$ the function $D\mapsto\|Dy\|^2$ is continuous by truncation, so the common lower bound holds throughout the support of $\mu$. The expected rank at zero equals the chosen lower density.

We use random operators on the lattice that transform under translation by conjugation by the lattice shift. On such bounded measurable families write

$$
\tau(A)=\mathbb E_\mu\mathrm{tr}(A_{00}).
$$

This is a positive trace. For example, expanding $\tau(A^*A)$ sums the expected squared Frobenius norms of the blocks $A_{j0}$. By translation these have the same sum as the blocks $A_{0j}$, giving $\tau(AA^*)$. Polarization gives cyclicity. All sums here are bounded by $d\|A\|^2$ for the squared norms.

The polar part of $DP$ has initial projection $P$ and final projection $D-F$, where $F$ projects onto $\mathrm{ran}\,D\cap\ker P$. The range is closed by the lower bound. The polar part is a measurable covariant family, given by $DP$ times the inverse square root of $PDP$ on $\mathrm{ran}\,P$, extended by zero. Thus

$$
\epsilon:=\tau(F)=\tau(D)-\nu.
$$

We will find a uniform positive lower bound for this excess.

## 2. A useful representation of the trace

Write $\mathcal K=L^2(\mu;\mathbb C^d)$, and let $e_1,\ldots,e_d$ be the constant coordinate vectors in this space. Denote the shifts of $L^2(\mu)$ by $U_n$, where $(U_n f)(D)=f((D_{k+n})_k)$. Multiplication by $D_n$ on $\mathcal K$ equals $U_n D_0 U_{-n}$, using the same shifts on every component. In the lattice direct sum conjugate by the diagonal unitary with blocks $U_n$, taking its adjoint on the left. The mask becomes the fixed multiplication projection $D_0$, hereafter written $D$.

Fourier transform the lattice variable with negative exponential sign. In a joint spectral representation of the commuting unitaries $U_n$, they multiply by $\exp(2\pi i n\cdot\eta)$. Conjugating the lattice multiplier therefore gives, at parameter $t\in\mathbb T^3$, the operator

$$
\Pi(t)=P(t+\eta)
$$

on the spectral fibers of $\mathcal K$, with the identity on the multiplicity space. This identity follows by translation of the Fourier variable and holds almost everywhere by Fubini, including for discontinuous symbols. The vectors $e_k$ belong to the shift-invariant part $\eta=0$. The fixed $D$ need not be diagonal in $\eta$.

For any operator family built from these operators by bounded multiplication, sums, adjoints and spectral calculus, the trace of $A^*A$ is

$$
\tau(A^*A)=\int_{\mathbb T^3}\sum_{k=1}^d\|A(t)e_k\|^2\,dt .
$$

Indeed the original basis vectors at site zero with constant coefficients become exactly the constant sections $e_k$. We can also use $\Pi(t-u)$ for any fixed $u$. This comes from a translated Fourier multiplier on the original lattice, still covariant. The stability bound holds for almost every $t$ on $\mathrm{ran}\,\Pi(t)$ by the direct integral inequality. Write $F(t)$ for the projection onto $\mathrm{ran}\,D\cap\ker\Pi(t)$. In particular, if $\|M(t)\|\le L$ for one of the families above, cyclicity gives

$$
\int\sum_{k=1}^d\|F(t)M(t)e_k\|^2\,dt
 =\tau(FMM^*F)\le L^2\epsilon. \tag{1}
$$

This step relates infinitely many spectral components to a finite number of input vectors.

## 3. A short arc across the boundary

Choose

$$
m=\lceil 8/c\rceil,\quad N=2^{80m},\quad h=(128N)^{-2},\quad K=2^{16m}.
$$

Let $n_j=(\cos\theta_j,\sin\theta_j,0)$, where $\theta_j=\theta_0+j/(16N)$ for $0\le j<N$. For the vector case take $\theta_0=0$ and $z=0$. For the scalar case take $\theta_0=\pi/4$ and $z=(-1/2,-1/2,0)$. For a common displacement $b$ in the cube $J=[-h/8,h/8]^3$, put

$$
t_j=b+z+R(1-h)n_j,\qquad s_j=b+z+R(1+h)n_j,
\qquad P_j=\Pi(t_j),\quad Q_j=\Pi(s_j).
$$

For almost every $b$ all required fiber inequalities hold at once, since $N$ is finite. We record three geometric facts.

**An extra column at zero.** At $\eta=0$ the vector case has the frequencies $t_j$ and $t_j-(1,0,0)$ on the inside. On the outside only $s_j-(1,0,0)$ remains. Indeed $\|b\|\le\sqrt3h/8<Rh$, the first coordinate is between 0.85 and 0.88, and the other coordinates have magnitude below 0.06. In the scalar case $t_j$ lies in $E$ and $s_j$ lies outside it. Both first coordinates of the planar pair are positive and less than 0.17, so the active defining sphere is the one centered at $z$. No other lift can be in $E$. In either case choose a unit vector $u_j$ in the constant coordinate space belonging to $\mathrm{ran}\,P_j$, orthogonal to the span at $t_j$ without the extra column. This span is zero for the scalar problem.

**Gains have bounded overlap.** Let $L_j$ be the set of $\eta$ where a lift in the ball or envelope at $s_j+\eta$ was absent at $t_j+\eta$, comparing the same integer lift. Write $1_{L_j}$ for the corresponding spectral projection. Then

$$
\sum_j 1_{L_j}\le 2048 I. \tag{2}
$$

To see this take $\eta\in[-1/2,1/2)^3$. Each component of a relevant integer lift is between $-2$ and $2$. There are at most 125 lifts and at most four defining balls per lift. A gain in an intersection requires a gain in one ball. For a fixed lift and ball, translation and rescaling reduce the gain condition to

$$
|x-(1+h)n_j|<1,\qquad |x-(1-h)n_j|\ge 1.
$$

Subtracting the squared distances gives $x\cdot n_j>1$, and $|x|<2+h$. The admissible interval for $x\cdot n_j$ has length at most

$$
h(|x|^2-2+h^2)/(1-h^2)\le 6h.
$$

The planar projection of $x$ has length greater than one. Thus a cosine belongs to an interval of length at most $6h$. On one circle this preimage has total length at most $4\sqrt{12h}$, by integrating the inverse cosine derivative. On the short arc it consists of at most two intervals. There are at most $2+16N\cdot4\sqrt{12h}<4$ sample indices, so even the rounded bound $4\cdot125\cdot4$ suffices.

**Motion of the spans.** For a frequency displacement $\delta$, the column $v(w+\delta)$ is obtained from $v(w)$ by a triangular matrix $S_\delta$. The linear part changing height into slopes has norm $|\delta|$. That changing slopes into second moments has norm at most $2|\delta|$, by the Frobenius norm of the symmetric outer-product sum. The second-order part has norm at most $|\delta|^2$. Therefore

$$
S_\delta^{-1}=S_{-\delta},\qquad
\|S_{\pm\delta}-I\|\le 2|\delta|+|\delta|^2 .
$$

Away from gains, the range at $s_j$ is contained in the shifted range at $t_j$. At $\eta=0$ we may first remove the extra column at $t_j$. Applying $S_{-\delta}$ to a unit vector in the later range changes it by at most $6h$, since $\delta=s_j-t_j$. Taking adjoints of the corresponding projection estimate gives, for every $v\in\mathcal K$,

$$
\|Q_j v\|\le\|P_jv-u_j\|+6h\|v\|+\|1_{L_j}v\|. \tag{3}
$$

In detail, on the complement of the gain set use the old projection $P'_j$ with the extra column removed on the invariant fibers. Then $P'_ju_j=0$, $P'_j\le P_j$, and $\|Q_j(I-P'_j)\|\le6h$ there. In the scalar case the ranges stay constant between membership changes.

Finally the symbols of the $P_j$ have total variation in operator norm at most 1002 along the ordered arc, **pointwise in $\eta$**. For a fixed lift and ball the membership test is a single cosine inequality and changes at most twice. Each change of projections costs at most one. On steps with no membership change the same shear estimate, in both directions, bounds projection distance by $6|t_{j+1}-t_j|$. The total arc length is less than $1/16$.

## 4. Controlling many reconstructions at once

For a column operator $Y:\mathbb C^N\to\mathcal K$ with columns $y_j$, use the norm $\|Y\|_4^4=\sum_{i,j}|\langle y_i,y_j\rangle|^2$. The map replacing each $y_j$ by $P_j y_j$ has norm at most 2048 in this norm.

Here is a proof. First consider increasing spectral projections $E_j$ and the new columns $z_j=E_jy_j$. For $i\le j$, $\langle z_i,z_j\rangle=\langle z_i,y_j\rangle$. It follows that

$$
\|Z\|_4^4\le 2\|Z^*Y\|_{\rm HS}^2\le2\|Z\|_4^2\|Y\|_4^2,
$$

using Cauchy-Schwarz for $ZZ^*$ and $YY^*$. A general symbol of variation at most 1002 is its initial value plus an integral of such increasing scalar cutoffs times contractions on the left. Explicitly, at each $\eta$, place consecutive intervals of lengths $\|P_{i+1}(\eta)-P_i(\eta)\|$ along $[0,1002]$, where here $P_i(\eta)$ denotes the fiber matrix. On interval $i$ take the normalized difference, multiplied in column $j$ by $1_{j>i}$. Use zero on unused lengths. For each fixed integration parameter the cutoff increases with $j$, although the jump time can depend on $\eta$. Apply the integral to each of the finitely many columns in the Hilbert space. Joint measurability and the uniform bound suffice, without any operator-norm measurability assumption. Integration and the triangle inequality give $1+1002\sqrt2<2048$. The construction uses finitely many measurable matrix functions.

Take the polynomial

$$
r_m(x)=\frac{\sin((2m+1)\arcsin\sqrt{x})}{(2m+1)\sqrt{x}},
\qquad p(x)=\frac{1-r_m(x)}x.
$$

The sine expansion gives $r_m(0)=1$ and degree at most $m$. The polynomial is the odd Chebyshev residual used in [Huang, equation 6.8](https://arxiv.org/pdf/2612.22017#page=31). More explicitly its terms before expanding $1-x$ are $(-1)^j\binom{2m+1}{2j+1}x^j(1-x)^{m-j}/(2m+1)$. Thus the sum of absolute coefficients of $p$ is at most $2^{3m}$. For $x\in[c^2,1]$ we have

$$
|r_m(x)|\le \frac{c}{16\sqrt{x}}\le \frac1{16}.
$$

Set $M_j=p(DP_jD)D$. Left multiplication by a fixed projection is contractive in the column norm. The preceding variation bound and the polynomial coefficient estimate give

$$
\|[M_j y_j]_j\|_4\le 2^{3m}2048^m\|Y\|_4\le K\|Y\|_4.
$$

The same bound works for the adjoint column map, since $D$ commutes with $DP_jD$ and $p$ is real. In particular $\|M_j\|\le K$.

For a fixed constant unit vector $e$, form columns $y_j$ by normalizing $1_{L_j}M_j e$ and dividing by $\sqrt N$, using zero when the vector vanishes. By (2) and pointwise Cauchy-Schwarz we have $\|Y\|_{\rm op}^2\le2048/N$. Also $\|Y\|_{\rm HS}^2\le1$, so $\|Y\|_4^2\le\sqrt{2048/N}$. The adjoint of the column operator $[M_j^*y_j]_j$ applied to $e$ gives the normalized lengths of the lost pieces. Therefore

$$
\frac1N\sum_j \|1_{L_j}M_j e\|^2\le K^2\sqrt{2048/N}.
$$

For $v_j=M_j u_j$ sum this estimate over the $d$ constant basis vectors, using Cauchy-Schwarz in their coefficients. We obtain

$$
\frac1N\sum_j \|1_{L_j}v_j\|^2
 \le dK^2\sqrt{2048/N}\le c^2/8. \tag{4}
$$

Indeed $m\ge8$, $c\ge8/m$, and the displayed middle expression is at most $2^{10-8m}$. Also $6h\le c/15$.

## 5. Turn the loss into a density bound

On $\mathrm{ran}\,P_j$, put $A_j=P_j D P_j$. Its spectrum lies in $[c^2,1]$. Polynomial multiplication gives $v_j=D p(A_j)u_j$. Consequently

$$
P_j v_j-u_j=-r_m(A_j)u_j,\qquad
\|v_j\|^2=\langle A_j p(A_j)^2u_j,u_j\rangle .
$$

Since $|1-r_m|\ge15/16$, the spectral bounds imply $\|v_j\|\ge15/16$ and $\|P_j v_j-u_j\|\le(c/15)\|v_j\|$. On $\mathrm{ran}\,D$ the kernel of $Q_j$ has projection $F(s_j)$. On the orthogonal complement of this kernel within $\mathrm{ran}\,D$, the lower bound is $c$, by taking the adjoint of $D$ restricted to $\mathrm{ran}\,Q_j$. Hence

$$
\begin{aligned}
\|F(s_j)v_j\|^2
 &\ge \|v_j\|^2-c^{-2}\|Q_j v_j\|^2\\
 &\ge (1-8/225)\|v_j\|^2-2c^{-2}\|1_{L_j}v_j\|^2 .
\end{aligned}
$$

The second inequality uses (3). By (4) the mean of the left side is at least $(1-8/225)(15/16)^2-1/4=153/256>1/2$. This also holds if we replace each left side by the larger sum $\sum_{k=1}^d\|F(s_j)M_j e_k\|^2$. That sum is measurable without making any measurable choice of $u_j$.

Integrate in $b\in J$. For each $j$ enlarge its integration domain in the variable $s_j$ to the full torus. Since $t_j=s_j-(s_j-t_j)$ with displacement independent of $b$, the family $M_j$ at this step is exactly the translated family allowed in (1). Its norm bound $K$ holds on the whole torus by the coefficient estimate. We conclude that

$$
K^2\epsilon\ \ge\ |J|/2=h^3/128,
\qquad \epsilon\ge 2^{-49-512m}\ge 2^{-5000/c}.
$$

The last inequality uses $m\le9/c$. This proves the claim.

## 6. Consequences and limits

For a periodic mask measuring all heights and fractions $a,b$ of full gradients and full Hessians, the left side is $1+3a+6b$. For the scalar envelope, retaining the mixed entries on a set of density $b$ gives the left side $b$. The sine factors in the main note transfer a lower stability bound to that envelope. The scalar projection argument also applies if different mixed pairs have different masks, one pair at a time.

The same assertions hold for the respective **lower** densities of irregular masks. One should take the lower density of the total rank where the theorem uses total rank. Separate lower densities cannot in general be added inside a lower limit.

Thus a sequence approaching either critical density must lose every fixed positive lower bound for the corresponding sampling problem. This does not predict the noise of a particular practical schedule. Sharp dependence on $c$ remains open here.

### Checks on the argument

* The density proof uses a lower norm bound. Mere uniqueness does not give the partial-isometry estimate used in step 5.
* The projections act on arbitrary lattice sequences. Their ranges encode the spectral restrictions. Treating every channel as an independent unrestricted signal would give a different dimension.
* On the torus the translated spherical boundaries can overlap. Step 3 counts each lifted sphere separately. The special arc guarantees an isolated rank change only on the invariant component.
* A variance bound on scalar indicators alone would leave out continuous rotation of the derivative columns. The triangular shift in step 3 controls that rotation.
* The exponent is intentionally loose. The result is a mathematical separation, with no numerical recommendation to deploy masks at such a tiny excess.
