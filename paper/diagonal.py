from layout import *

def layers(a):
    t=a.y
    for z in range(3):
        cx=L+body*(.1666667+z/3)
        draw(cx,t-10,'z = '+str(z),'Sb',9.4,sea,'c')
        for x in range(5):
            for y in range(5):
                r=(x+y+z)%7
                col=red if r in (1,4) else sea if r==0 else line
                px=cx+(x-2)*22.5
                py=t-121+y*22
                dot(px,py,9.1,col)
                draw(px,py-3,r,'Sb',8.4,colors.white if r in (0,1,4) else ink,'c')
    a.y-=146

a=Page(5,'Where the 22 readings go','Theorem A  /  the diagonal direction','Move a step along any one of the three axes and the label advances by one.')
a.p('Here are three slices of the same cubic grid. In each slice x increases to the right and y increases upwards. Every site is sampled for height. Teal adds a gradient. Rust adds a gradient and all three mixed curvatures.')
layers(a)
a.eq('Label r = x + y + z   mod 7.     Gradient at 0,1,4.     Mixed at 1,4.',size=11.4)
a.p('At (2,1,1) the sum is 4. We take seven numbers there. At (2,1,2) the sum is 5, so we take just one. An entry such as xy means we change y and measure how the x slope changes. Equality of mixed partials lets us count xy and yx once.')
a.h('Why people might still prefer a different rule')
a.p('Some instruments produce the entire Hessian in one operation. In that case a mixed entry and a pure one may have to be bought together. Our second setup therefore requires a whole gradient wherever a Hessian is taken, and charges six readings for that Hessian.')
a.table(['Allowed curvature purchase','Best total','How to label a point'],[
 ('Individual entries','22','x + y + z  mod 7'),
 ('Whole Hessians, nested','25','x + 2y + 3z  mod 7')],[.45,.17,.38],rh=25,high=(1,),align='lcl')
a.note('The comparison class','These are exact minima for the entire frequency class, with an index-seven sublattice of periods in the integer grid. The lower bounds allow all signed orientations. If we restrict the allowed frequencies to a small periodic cube, the answers can change. Page 12 gives an explicit example.')
a.end()

a=Page(6,'Why twenty-one always loses','Theorem A  /  necessity','A periodic reading gives one equation on waves that share its phase under every period shift.')
a.p('Every index-seven sublattice is the kernel of a label g · n modulo 7. Its quotient is a group of prime order, hence cyclic. There are (7³−1)/6 = 57 choices, since multiplying a nonzero g by a unit leaves its kernel fixed.')
a.p('Two frequencies agree in phase on this lattice precisely when their difference modulo integers is kg/7. Indeed the ratio is a character of the seven-element quotient. Fix a frequency θ. For each k = 0,…,6, count the waves in B equal to θ + kg/7 modulo integers.')
a.table(['Generator g','28θ','Waves together','Lattices of type'],[
 ('(1,0,0)','0, 10, 14','28','3'),('(1,1,0)','2, 14, 14','26','6'),
 ('(1,2,0)','0, 0, 12','24','12'),('(1,1,1)','0, 14, 14','22','4'),
 ('(1,1,2)','1, 1, 22','23','12'),('(1,1,3)','1, 1, 21','23','12'),
 ('(1,2,3)','2, 14, 18','25','8')],[.235,.255,.25,.26],rh=21,align='llrr',high=(4,))
a.p('The types identify axis permutations and sign changes. The counts in column three are explicit witnesses. To check a row, reduce the three coordinates of 28θ + 4kg modulo 28. For each remainder t try both t and t−28. Keep triples with sum of squares less than 588.')
a.h('Why the table applies to any repeated linear sensor')
a.p('On the span of the waves in a row, a period shift multiplies every coefficient by the same complex number. All translated copies of a linear reading therefore repeat the same equation up to a common factor. With fewer equations than coefficients, some nonzero field produces zero readings.')
a.p('The strict inequalities persist if we displace the whole group slightly. For ordinary Fourier sampling channels this gives rank deficiency over a set of positive measure, so the obstruction also applies to square-integrable fields.')
a.note('What the table buys us','Only the type (1,1,1) can possibly use 22 readings. The next two pages check that the rule on page 5 actually attains this bound. Lean separately verifies a witness for every nonzero generator triple.')
a.end()

a=Page(7,'A finite test for every frequency','Theorem A  /  geometry','The center of the frequency ball can move continuously. The patterns it contains are finite.')
a.p('Use g = (1,1,1) and write a frequency group as (v+t)/7 with real shift t and integer triples v whose coordinates agree modulo seven. A triple is present when 4|v+t|² < 147. After subtracting the first triple in lexicographic order, the set contains zero. Every other triple has nonnegative lexicographic sign and squared length below 147, because it is a difference of two points inside the ball.')
a.h('Find one ball that contains the whole group')
a.p('There are just 82 candidate relative triples. The smallest closed ball enclosing an allowed group has radius strictly below √147/2. Its center lies in the convex hull of its contacts. Otherwise a step toward their convex hull reduces all the active distances. A minimal convex representation needs at most four affinely independent contacts in three dimensions.')
a.p('Starting from a contact, call the vectors to the others uᵢ. Write the relative center as a weighted sum of those vectors. Equal squared distances to the contacts give a small linear system.')
a.eq('2 ∑ⱼ (uᵢ · uⱼ) wⱼ = |uᵢ|².     Relative center = ∑ⱼ wⱼ uⱼ.',size=11.9)
a.p('Enumerate the possible contacts. Check positive weights and the radius by integer determinants. Keep the origin inside the ball too. At each successful center include all allowed triples, restoring negative ones as well. This covers the original group. A smaller set inherits independence from any larger system with independent columns.')
a.table(['Points in a maximal group','19','20','21','22','Total'],[
 ('Groups, up to shift and inversion','3','18','36','22','79')],[.495,.1,.1,.1,.1,.105],rh=25,fs=8.85,align='lccccc')
a.p('The search gives 7,365 centers and 366 patterns up to translation and central inversion. Removing subsets leaves the 79 groups above. Testing at a convenient center is valid because the next page proves that shifting all frequencies preserves rank.')
a.note('A useful near miss','One apparently fatal triangle has squared sides 66, 125 and 131. Its smallest enclosing radius squared is 7205/196. That is just 1/98 above the allowed 147/4. Rounding the cutoff in a geometry test could admit an impossible set of waves.')
a.end()

a=Page(8,'A certificate for reconstruction','Theorem A  /  rank','A check with small integers can prove that a matrix of complex waves has independent columns.')
a.p('For each group take ζ = e(1/7). A wave indexed by v gives a phase ζ raised to r v₁ at label r after removing a common phase. Multiply by 1 for height, by the relevant frequency coordinate for slope, or by the product of two coordinates for mixed curvature.')
a.h('Why the arbitrary shift t can be removed')
a.p('Under a common frequency shift δ, the slope along x gains δₓ times the height. The xy moment changes by')
a.eq('δₓ Mᵧ + δᵧ Mₓ + δₓ δᵧ M.')
a.p('All these lower rows are present at that same label. The change is triangular with inverse obtained by using −δ. Rank is unchanged. Set t to zero and clear the factors of seven. Matrix entries now have the form of an integer times a seventh root of unity.')
a.h('A one-way test')
a.p('At the prime 29 the residue 7 has order seven. Any integer polynomial vanishing at ζ is divisible by 1 + X + … + X⁶, so it vanishes at 7 modulo 29. If a matrix minor survives this substitution it must have been nonzero over the complex numbers. A zero after the substitution alone would be inconclusive.')
a.p('The Python checker certifies all 79 patterns using two other primes. With fixed labels, only finitely many matrices are needed. The shifts t can be bounded in a fundamental domain, so the triangular changes and their inverses are uniformly bounded. Parseval then transfers the bounds to square-integrable fields.')
a.note('What Lean verifies independently','Start with arbitrary finite real frequencies and complex amplitudes. Take actual directional derivatives. Separate the groups by period translations. A tree with 915 leaves checks all possible supports using 3,666 geometric exclusions. The remaining columns fit one of 406 matrices with verified left inverses modulo 29. Lean also verifies the transfer to complex rank.')
a.small('The proof files, generator and exact theorem names are in the repository. The Python program may suggest a certificate. Acceptance is decided by Lean without trusting the program.')
a.end()

a=Page(9,'Which placements work?','Theorem A  /  classification','A simple arithmetic rule predicts every working placement in the 22-reading Cartesian family.',base=10.4,lead=14.85)
a.p('Keep all heights and buy each gradient whole. Buy individual Hessian entries only where a gradient is available. Use the only possible generator type from page 6, represented by g = (1,1,1).')
a.h('Why three gradient labels are forced')
a.p('Each mixed pair must be observed at least twice. For its sine product on page 4 choose envelope frequencies ±(1,1,1)/14. The largest squared radius of the waves is 129/196. The carriers differ by g/7, so one mixed label admits cancellation. All other channels vanish. This leaves money for at most three gradient labels.')
a.p('Even two complete Hessians and gradients at labels r,s fail. Set u = (x+y+z)/7. Consider')
a.eq('sin(π(y−z))  sin²(π(u−r/7))  sin²(π(u−s/7)).',size=12.3)
a.p('The first factor kills every height. At the two selected labels the vanishing order is at least three. The two carrier directions are orthogonal, so the largest squared radius is 1/2 + 12/49, strictly below 3/4. We need three gradient labels and two readings of each mixed pair.')
a.h('A test you can apply without a computer')
a.p('If the three gradient labels form an arithmetic progression modulo seven, read all three mixed entries at its midpoint. Each mixed entry also needs one endpoint, chosen independently. With any other triple, each mixed entry can use any two of the three labels.')
a.table(['Gradient triples','Triples','Working choices each','Total'],[
 ('Arithmetic progression','21','8','168'),('Other','14','27','378'),('All','35','','546 of 945')],[.37,.14,.275,.215],rh=21,fs=9.0,high=(3,))
a.p('For 0,1,4 the middle is 4, since 0 and 1 are three steps away in opposite directions. The three pairs at 1 and 4 pass. Moving them all to 0 and 1 fails.')
a.small('The proof reduces to 28 symmetry classes and uses the 79 groups. To certify failure the checker proves an entire determinant is zero, using all six primitive roots at enough distinct primes to exceed an integer coefficient bound. SEVEN.md gives the details.')
a.end()

a=Page(10,'The price of a near miss','Theorem A  /  conditioning','Two exactly invertible rules can differ by orders of magnitude once readings have errors.',base=10.45,lead=14.95)
a.p('Use Euclidean error after the derivative normalization on page 3. Count each recorded mixed entry once. Divide each Fourier row by √7 as required by Parseval. The worst inverse gain is the supremum of the reciprocal of the smallest singular value over legal groups. Smaller is better.')
a.h('Three ways to spend the same 22 numbers')
a.p('For each mixed pair in the order xy, xz, yz, name the gradient label that omits it. The simple rule has omissions 0,0,0. A slight improvement moves the yz reading from label 1 to 0.')
a.table(['Slope labels','Omitted labels','Worst inverse gain'],[
 ('0, 1, 4','0, 0, 1','35.474 to 35.476'),
 ('0, 1, 4','0, 0, 0','35.479 to 35.481'),
 ('0, 1, 2','0, 0, 2','above 6,700')],[.26,.32,.42],rh=24,fs=9.2,align='llr',high=(1,))
a.p('The winner is unique up to translation and reversal of labels and permutation of axes. Every other working class outside the top two exceeds 53. The simple rule is almost as good as the winner, with the convenience of asking for the same three mixed entries together.')
a.h('How to check such a small difference')
a.p('Cover all common frequency shifts by boxes. At each center a numerical solver proposes a left inverse. Round its entries to rational numbers, check the residual using integers, and account for the entire box by the triangular shift on page 8. This first check settles most of the comparison.')
a.p('For the last six difficult groups, three spherical boundaries squeeze feasible shifts into a thin region. Cover it with triangular prisms. Across each prism the square inverse varies quadratically. When averaging vertex values, linear terms cancel and a variance bound controls the remainder. Check every one-column deletion separately over the original box.')
a.note('What the numbers mean','These are strict bounds for one specified worst-case metric. The 25-reading rule has gain between 17 and 25. Other units and different noise models can change the ranking. NOISE.md gives the inequalities and a matched set of 22 waves where both finalists can be tested.')
a.end()
