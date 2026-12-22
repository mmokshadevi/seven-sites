from layout import *

a=Page(11,'Why 25 readings work','Theorem B  /  full Hessians','Use slopes at 0, 1, 2, 4 and one full Hessian at 0. Keep every height.')
a.p('It suffices to prove that zero data imply f = 0. Heights give M = 0. Use the new label g · n modulo 7 with g = (1,2,3). Restricting a measurement to one label r folds together the seven residues ξ(k) = θ + kg/7 modulo 1. After removing a common phase, the k-th contribution has multiplier ζ^{rk}, where ζ = e(1/7). This follows by summing the seven roots of unity for the indicator of label r.')
a.h('Step 1. Diagonal curvature supplies a fifth slope reading')
a.p('Fix axis i. A nonzero Mᵢ needs both choices of that coordinate. The candidate values of ξᵢ lie in (1−R,R). In a seven-residue group they lie on a translated 1/7 grid. The span of the active ones is at most 4/7.')
a.p('Indeed, a larger span could only be 5/7. Choose the negative frequency at its low end and the positive frequency at its high end. Their separation along i is 12/7. In the two other coordinates the wrapped separations are 3/7 and 1/7, in some order. This follows by multiplying the other two components of g by 5/gᵢ modulo 7. The squared distance would be at least 154/49 > 3, greater than the squared diameter of B.')
a.p('Index the resulting five slots by t = 0,…,4, padding unattained slots with zero. Write their moments as bₜ. The slot numbers correspond to k = k₀ + t/gᵢ modulo 7. Define')
a.eq('P(z) = b₀ + b₁ z + b₂ z² + b₃ z³ + b₄ z⁴.')
a.p('The four slope labels give four distinct roots ζ^{r/gᵢ} of P, including 1. Division in an exponent means multiplication by the inverse modulo 7. At label 0, the diagonal curvature gives ∑ (2ξᵢ − 1)bₜ = 0. Since ξᵢ increases by 1/7 per slot and P(1) = 0, this is P′(1) = 0. Five roots counted with multiplicity force this polynomial of degree at most four to vanish.')
a.h('Step 2. One mixed reading separates every remaining square')
a.p('A nonzero shift kg/7 has absolute wrapped components 1/7, 2/7 and 3/7 in some order. Two points of E can differ only by a vector d in 2E, so |d|² + 2(|dᵢ|+|dⱼ|) < 1. Even the nearest representatives give at least 14/49 + 6/7 = 8/7. Thus each pair contributes at most one unknown in the orbit. Its mixed derivative on label 0 recovers it. Page 4 now gives every coefficient.',gap=9)
a.note('Turning uniqueness into a reconstruction','For nonzero data, recover M first. Subtract the slope and diagonal predictions of the nearest frequency carrying that mass. Solve the five equations for each axis. Subtract the now-known terms from the mixed readings and recover the remaining double switches. The argument works for any four slope labels that include the Hessian site.')
a.end()

a=Page(12,'Why twenty-four cannot do it','Theorem B  /  necessity','The period lattice is now the kernel of (1,2,3) modulo seven.')
a.p('Choose θ = (1,7,9)/14. Add k(1,2,3)/7 and reduce each coordinate to its distance from the nearest integer. The table gives these distances in units of 1/14. For a coordinate with entry a, the two magnitudes are a and 14−a. Count the choices whose squared magnitudes sum to less than 147. A tie still represents two different frequencies.')
a.table(['k','Distances × 14','Single switches','Double switch','Modes'],[
 ('0','1, 7, 5','y, z','yz','4'),('1','3, 3, 1','x, y','none','3'),
 ('2','5, 1, 7','x, z','xz','4'),('3','7, 5, 1','x, y','xy','4'),
 ('4','5, 5, 5','x, y, z','none','4'),('5','3, 1, 3','x, z','none','3'),
 ('6','1, 3, 3','y, z','none','3')],[.08,.24,.28,.22,.18],rh=20.8)
a.p('The counts include the nearest wave and sum to **25**. All these waves transform by the same phase under translations of the period lattice. A scalar linear measurement repeated on that lattice therefore gives only one linear equation in their coefficients. With 24 such channels the nullspace is nonzero. The 25 frequencies remain allowed under a small common displacement, so this is also an obstruction for square-integrable spectra.')
a.h('What if we change the seven-site arrangement?')
a.p('Keep all heights and take a full gradient wherever a full Hessian is taken. No Hessians leave the four-corner ambiguity. Two Hessian labels already cost 7 + 2(3+6) = 25. For one label, pages 14-15 show that success forces the (1,2,3) type, even if all slopes are available. The witness above then applies.')
a.note('An exception on a small periodic cube','On a cube of side exactly seven, just 925 waves are available. The 49 groups have at most 22 columns. All 15 choices of three gradient labels including the Hessian label work. Thus 22 readings suffice even on this lattice for that smaller class.')
a.small('Every compatible cubic period of side N ≥ 14 needs 25 on this lattice. If N is a multiple of 14 the witness is present. Otherwise N ≥ 21. Round θ to the nearest grid point. The shift is at most √3/42, less than the radial slack √3/2 − √131/14 of the 25 waves. All survive.')
a.end()

a=Page(13,'Which four slope labels?','Conditioning  /  seven sites','The nonzero squares modulo seven balance the three axis solves.')
a.p('For each axis recenter the slots on page 11 to t = −2, −1, 0, 1, 2. They can be chosen so that the middle coordinate ξ₀ has |2ξ₀−1| < 0.161. Start at the permissible center nearest 1/2. If the nearest grid point is allowed, its distance is at most 1/14. Otherwise an extreme active slot is two steps from the center, giving |2ξ₀−1| < 2R−1−4/7 < 0.161.')
a.p('After unit phase factors are removed, the four slope rows are indexed by r in the chosen set A. The fifth row comes from the diagonal. Normalize the five rows by √7 and set c equal to the inverse of gᵢ modulo seven. The centered matrix has entries')
a.eq('B_{r,t} = ζ^{rct} / √7,       B_{last,t} = (2t/7) / √7,       c ∈ {1,4,5}.',size=11.65)
a.p('The actual fifth row adds (2ξ₀−1) times row zero. Undoing this shear increases the operator norm by a factor at most 1.161. Padding from fewer columns can only lower the smallest singular value in the bound.')
a.table(['Choices with 0 in A','Smallest centered singular value, worst axis'],[
 ('0, 1, 2, 4 or 0, 3, 5, 6','between 0.09465 and 0.09466'),
 ('Any of the other 18 choices','below 0.05660')],[.422,.578],high=(1,),fs=9.0)
a.p('The integer check on page 16 verifies these comparisons. In the first row the actual solve has minimum singular value above 0.0815. For each other choice, the page 12 group realizes a centered system below 0.05660 on at least one axis, since all three use the five positions centered at 1/2. Thus the two reflected square patterns minimize the worst inverse norm for this part of the decoder.')
a.h('A conservative bound for all the measurements')
a.p('Use Euclidean norms on the seven-residue block. Give each sampled Fourier row the factor 1/√7. Let a, b and c denote the data norms for heights, for slopes and pure second derivatives together, and for mixed derivatives. Let r = ∥R∥ and s = ∥C∥ for the residuals on page 4, over the whole block.')
a.eq('r ≤ (a+b)/0.0815,     s ≤ √7 (c + √3 a/4 + r),     ∥coefficients∥ ≤ a + 2r + 2s.',size=10.72)
a.p('Indeed the removed baseline in the slope solve has norm at most √(15/16) a because |νᵢ| ≤ 1/2. In the mixed solve each residual Rᵢ occurs twice, each time with multiplier at most 1/2. A single-switch difference matrix has norm at most 2, and each disjoint square stencil has norm 2. Cauchy-Schwarz now gives ∥coefficients∥ ≤ 130 ∥data∥. The separate certificate on page 10 sharpens 130 to 25.',gap=3)
a.end()

a=Page(14,'A sparser curvature schedule','Theorem C  /  all slopes available','Change the question. Keep every height and gradient. How rarely can we take a Hessian?')
a.p('Use a full-rank sublattice of index N in ℤ³. There are N possible labels, called cosets. Pick m of them for Hessian measurements. A cyclic example takes g · n modulo N and selects a list of residues. The table gives the largest possible N at fixed m, allowing **all** sublattices, including noncyclic quotients.')
a.table(['m','Max N','A working g','Hessian labels','Site fraction'],[
 ('1','7','(1, 2, 3)','0','1/7'),
 ('2','20','(2, 5, 8)','0, 3','1/10'),
 ('3','36','(1, 11, 13)','0, 3, 9','1/12'),
 ('4','48','(1, 12, 17)','0, 4, 8, 27','1/12')],[.09,.14,.245,.31,.215],rh=26,high=(3,),align='crllr')
a.p('Here four labels do no better in density than three. For each row the optimal underlying sublattice is unique up to signed coordinate permutations. The labels themselves need not be unique. This is a finite computer-assisted theorem. Its exact checks are described over the next two pages.')
a.h('Why this reduces to a small geometric test')
a.p('The reciprocal group G comprises the frequencies modulo 1 that are constant in phase on the period lattice, meaning e(u · n) = 1 for every period n. It contains N points. An envelope from page 4 is sampled on the chosen cosets. At any frequency θ, each coset contributes one equation among the frequencies in (θ + G) ∩ E, using the corresponding permutation of E.')
a.eq('If  m + 1  points of G fit in a translate of E,  m labels cannot suffice.',size=11.4)
a.p('Strict inclusion gives an open set of failures, not just an isolated boundary event. Conversely, for cyclic G generated by g/N, label a puts the entry e(ak/N) in column k. If every such set has at most m columns, consecutive labels 0,…,m−1 give an invertible Vandermonde minor. The displayed, often better-conditioned labels are checked directly.')
a.note('Two different measurement budgets','One Hessian in twelve assumes all gradients. In the seven-site theorem, only four gradients in seven are available. When every gradient is known, the three mixed second derivatives suffice at the selected sites.')
a.end()

a=Page(15,'Ruling out every larger period','Finite certificate  /  geometry','The upper bound uses exact distances. Equality at the cutoff excludes a collision.')
a.p('A basis for a period lattice can be put in triangular form. Choose the smallest positive axial step along x, then the smallest positive y step in the xy plane, then the smallest positive z step. Reduce earlier components modulo the previous columns. The basis columns are (a,0,0), (b,c,0), (d,e,f), with acf = N, 0 ≤ b,d < a and 0 ≤ e < c.')
a.p('Writing the condition that each dot product is integral gives every reciprocal group element. Its three integer numerators modulo N are')
a.eq('( i c f,    (a j − b i) f,    a c k − d c i − e(a j − b i) ).',size=11.8)
a.p('Here 0 ≤ i < a, 0 ≤ j < c, 0 ≤ k < f. This lists each element once. Divide by N. A signed permutation changes neither the problem nor its answer. The program checks that the orbit sizes add up to the number of triangular bases.')
a.h('An exact collision certificate')
a.p('Place the active axes first. Translate one group element to zero. A difference vector t can only occur if |t|² + 2(|t₁|+|t₂|) < 1, the open set 2E. Its first two absolute coordinates are below √2−1 and the third is below 1. Thus the first two shortest lifts are forced. Try both possible lifts of the third. Keep tuples with all pair differences in 2E.')
a.p('For each remaining tuple Q of m+1 lifted integer numerators, ask whether the following points fit inside an open ball of squared radius 3N².')
a.eq('(2q₁ ± N, 2q₂ ± N, 2q₃),      q ∈ Q,     both signs independent.',size=11.5)
a.p('This is exactly the defining inequality of E. A rational center inside every constraint proves a collision. For the reverse test, a minimum enclosing ball has its center in the convex hull of its contact points, or one could move it toward that hull to shrink the radius. At most four affinely independent contacts suffice in three dimensions. Compute their circumcenter by integer determinants. Nonnegative barycentric weights certify that no smaller ball works by averaging squared distances.')
a.table(['m','Indices checked','Triangular bases','Symmetry classes'],[
 ('1','7-18','4,000','364'),('2','20-37','29,571','1,901'),('3','36-56','91,066','5,088'),('4','48-75','212,906','11,119')],[.11,.25,.32,.32],rh=18,fs=8.85)
a.small('Page 17 proves N < 19m. Ranges for different values of m overlap. The bases in separate rows should not be counted as disjoint sets.')
a.end()

a=Page(16,'The cost of a poor choice','Finite certificate  /  conditioning','The same number of readings can lead to dramatically different sensitivity to noise.')
a.p('For a cyclic group of order N let J be a set of simultaneously colliding envelope frequencies, identified by their multiples of g/N. For label set A, form the matrix')
a.eq('T_{a,j} = e(aj/N) / √m,       a ∈ A,   j ∈ J.')
a.p('Let l be the least singular value over all legal blocks and u the greatest. A block with a single column has singular value 1. The condition ratio u/l refers to recovery of the missing envelopes after the known height and gradient contributions have been removed. The worst inverse gain in that normalization is 1/l.')
a.table(['N','Labels','l near','u near','Ratio u/l'],[
 ('7','0','1','1','1.00'),
 ('16','0, 7','0.66666','1.24723','1.87'),
 ('20','0, 3','0.33014','1.37514','4.17'),
 ('36','0, 1, 2','0.01719','1.68256','97.89'),
 ('36','0, 3, 9','0.38557','1.46935','3.81'),
 ('48','0, 1, 2, 3','0.00288','1.84409','639.56'),
 ('48','0, 4, 8, 27','0.35504','1.42079','4.00')],[.11,.29,.2,.2,.20],rh=21,high=(5,7),align='llrrr')
a.small('The rows use the g values on page 14. The extra N = 16 example uses g = (1,3,5). Decimal values are illustrative. The verifier brackets each extremal singular value between consecutive multiples of 0.00001.')
a.p('For N = 36 the labels 0,3,9 maximize l. The 108 choices up to translation and reversal include 107 competitors, each ruled out by a block with least singular value at most 0.38557. For the chosen labels it is strictly above that number. This compares one particular noise criterion on this fixed period. Of the 595 triples containing zero, 103 fail exact recovery. The checker reduces three-column determinants modulo the cyclotomic polynomial x¹² − x⁶ + 1 and tests two-column phase coincidences directly.')
a.h('How to certify a real-valued inequality with integers')
a.p('Enumerate all legal column subsets by the same lift and ball test as on page 15. Use the leading principal minors of T^{H} T − t²I and t²I − T^{H} T, with H denoting conjugate transpose, to test strict definiteness. Multiply by a common denominator. Each determinant is a real sum of roots of unity with integer coefficients, so only cosines are needed. The program encloses those cosines using rational bounds on π from Machin’s identity and a degree-60 Taylor expansion. It stops on an uncertain sign. The five-column test on page 13 uses the same procedure with the additional real derivative row.')
a.end()
