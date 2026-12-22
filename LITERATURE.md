# What might be new?

**The most promising claim is the sharp 22-reading rule and the classification around it.** The search did not turn up a prior statement of the same seven-label result. That is a reason to invite scrutiny. It cannot establish priority.

Review date: 22 December 2026. This is a research note developed with AI assistance. It has not been independently peer reviewed. The [Lean project](PROOFS.md) addresses whether specific statements follow from their definitions. It says nothing about who reached them first.

## Short assessment

| Claim in this project | Assessment after searching |
|---|---|
| A grid confuses frequencies separated by reciprocal vectors. Derivatives help distinguish them. | Classical sampling theory. |
| Finite groups can be checked by the rank of their measurement matrices. | Standard multichannel sampling. |
| Open-ball cutoff for all order-$m$ derivatives on a cubic grid in dimension $d$ | Short consequence of established lower-set interpolation. We have not located the exact Euclidean formula in the sources checked and do not claim priority for it. |
| Exactly 22 for the specified index-seven model, and 25 under full nested Hessians | Specific results to compare with prior work. Both constructions and the stated linear obstructions have finite-sum Lean proofs. |
| All 945 Cartesian choices, the midpoint criterion and the two close noise finalists | Specific classification and optimization. Independently checkable finite certificates. |
| Maximal indices 7, 20, 36 and 48 for one through four Hessian classes when every gradient is available | Specific simultaneous sampling problem for three related spectral regions. Indexed lattice enumeration itself is established. |
| Prime Fourier minors with repeated roots | A confluent consequence of classical arguments. The main question is the application to nested derivative patterns. |
| Simultaneously approaching the two limiting sample counts with nested labels | An explicit construction in this model. Related general near-critical sampling results are extensive. |
| Positive density excess at fixed stability for the scalar envelope | Qualitatively implied by recent results. The quantitative estimate and the changing ten-channel subspace need a separate comparison. |
| Normal directions on a closed set, and sharp noise exponents on two or three tracks | Connected to older extension and optimal recovery methods. We have not established priority for the exact formulations. |

## Sampling and derivatives

[Petersen and Middleton (1964)](https://rainbow.ldeo.columbia.edu/~alexeyk/Papers/PetersonMiddleton1964.pdf) studied multidimensional fields observed through amplitudes and gradients. Their equations in section 3 make the reciprocal overlap explicit. The discussion following equation (3.18) motivates the need to check independence. Merely having enough channels for the number of aliases can mislead.

For example, the frequencies $(\pm1/2,\pm1/2,0)$ give four aliases in three dimensions. Four value-and-gradient rows are available, yet the third slope vanishes. The alternating four corners sum to zero in the other three rows. This persists for a small common displacement, since the four points stay coplanar. The example challenges a count-only reading of the overlap rule. It makes no claim to disprove an entire paper.

[Montgomery (1964)](https://doi.org/10.1080/00207216408937718) and [Montgomery (1965)](https://doi.org/10.1080/00207176508905452) are important early leads. The full texts were not available for a complete comparison in this review. Their existence is an additional reason to avoid broad originality claims about higher derivatives.

[Cheung's multidimensional generalized sampling chapter](https://doi.org/10.1007/978-1-4613-9757-1_3) and [Izen (2005)](https://doi.org/10.1109/TSP.2005.847841) provide context for multichannel expansions. [Adcock, Gataric and Hansen](https://arxiv.org/abs/1411.0300) give sufficient conditions for nonuniform sampling with derivatives or clusters. [Norvidas, Theorem 1.1](https://arxiv.org/pdf/1908.07351#page=3) uses mixed partials in several variables for a box spectrum on a common grid. The example in this project fixes a Euclidean ball, requires all integer heights, and assigns different derivative rows to particular sites.

[Dyn and Floater (2014)](https://doi.org/10.1016/j.jat.2013.09.008) discuss multivariate interpolation on lower sets. In the dimension-independent argument here, sorting the aliases on each axis by magnitude gives such a set. That is exactly why a product of one-dimensional Newton factors works.

## Periods, density and conditioning

[Lu, Do and Laugesen (2009)](https://doi.org/10.1109/TSP.2009.2013904) use Hermite normal forms in the search for sampling lattices. [Unnikrishnan and Vetterli (2012)](https://doi.org/10.1109/ISIT.2012.6283507) study unions of shifted lattices. [Venkataramani and Bresler (2001)](https://lanterman.ece.gatech.edu/wp-content/uploads/sites/466/2002/12/raman_optimal_subnyquist.pdf) develop periodic nonuniform multiband designs. [Frederick (2018)](https://doi.org/10.1016/j.laa.2018.06.014) studies higher-dimensional stability. [Barnett](https://arxiv.org/abs/2004.09643) shows how poorly contiguous Fourier submatrices can behave. None of these general methods by itself identifies the present three-label omission rule.

[Landau (1967)](https://doi.org/10.1007/BF02395039) supplies the density principle. The trace argument used here on vector sequences is a specialization. For near-critical exponential frames see [Bownik and van Velthoven](https://arxiv.org/abs/2411.19562), and for the critical case see [Enstad and van Velthoven](https://arxiv.org/abs/2511.20438).

[Wan](https://arxiv.org/abs/2609.16674), [Ortega-Cerdà](https://arxiv.org/abs/2609.18426) and [Huang](https://arxiv.org/abs/2612.22017) changed the assessment of the last question in the first draft. In particular, Remark 6.4 of Ortega-Cerdà and Theorem 1.1 of Huang already imply the qualitative scalar gap. Huang's Theorem 1.3 gives a quantitative result for balls. See also [Huang's study of redundancy](https://arxiv.org/abs/2612.28816). [Our written argument](STABILITY.md) adapts their techniques to an intersection of balls and to Fourier fibers whose rank **and orientation** change with frequency. An earlier version of this project posed the stability question without these qualifications.

## Arithmetic and interpolation

[Frenkel's proof](https://arxiv.org/abs/math/0312398) of the prime Fourier minor theorem supplies the reduction at $1-\zeta$. Repeated evaluations coalesce under this reduction. The Euler derivative argument works even for exponents above the prime provided they have distinct residues. A second route is to combine the alternant argument in [Evans and Isaacs, Theorems 5 and 6](https://mathweb.ucsd.edu/~revans/Vandermonde.pdf) with [González-Serrano and Maximenko's bialternant formula](https://arxiv.org/abs/2312.15680) for repeated variables. We treat the lemma as supporting mathematics.

The specific application lets pure curvature at a gradient site provide a second root condition for a slope. This permits fewer gradient sites at the same time as the mixed derivative density approaches the envelope volume. Counting dimensions alone would not have supplied such a construction.

## Off the grid

[Whitney's extension theorem](https://doi.org/10.1090/S0002-9947-1934-1501735-3) underlies the ambiguity argument. See [Bierstone, Milman and Pawłucki](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n1-p06.pdf) on higher tangents and [Fefferman and Shaviv](https://ems.press/journals/rmi/articles/10143991) on ideals of jets. Our setting fixes every derivative below order $m$ **at every point of the set**. This assumption matters when comparing it to the jets at one point of functions whose values vanish on a set. [Work on Cartesian internal coordinates](https://www.sciencedirect.com/science/article/pii/0301010487802057) also predates the rotational identities used here.

The path estimates balance deterministic measurement errors and the modulus of continuity of a Hessian. The main details to compare are exact heights on both outer tracks, a lower perturbation preserving those heights, and the change when a third height is available. The upper estimators themselves are elementary divided differences.

## Search limits

The search covered combinations of multidimensional Hermite sampling, gradient and mixed derivative samples, generalized sampling expansions, multicoset and shifted-lattice sampling, frequency balls, minimum density, Fourier submatrix conditioning, confluent Fourier minors, jets of vanishing functions, and optimal recovery on tangent curves. We checked papers and bibliographies, including citations to older work and recent preprints. Older paywalled texts, terminology in other languages, theses and work indexed under other formulations remain gaps.

A useful earlier reference would specify which observations are compulsory, whether observations repeat on the same lattice, the spectral region and the noise norm. An equivalent result under a different parametrization would be particularly welcome.
