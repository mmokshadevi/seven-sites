# What Lean checks

The [root file](SevenSites.lean) imports the project and prints the logical dependencies of the main results. For build and replay commands see [REPRODUCE.md](REPRODUCE.md).

## Start with the statements

A frequency is a triple of real numbers, in cycles per grid step. A site is a triple of integers. In [Calculus.lean](SevenSites/Calculus.lean), `field s b` is the finite sum

$$
F(x)=\sum_{f\in s} b(f)\exp(2\pi i f\cdot x).
$$

The set $s$ need not lie on a rational grid. The operator `D v F x` in the formal code takes the ordinary real derivative at zero of $t\mapsto F(x+tv)$. The paper separately uses a normalized Fourier derivative, also called $D$. Multiplying a channel by the known nonzero normalization cannot change whether its readings vanish.

| Theorem | What it says | Source |
|---|---|---|
| `SevenSites.Diagonal.twenty_two` | If $|f|^2<3/4$ for every term and the simple 22 readings vanish, every coefficient in the sum is zero. | [TwentyTwo](SevenSites/TwentyTwo.lean) |
| `SevenSites.Periods.index_seven_lower` | For every nonzero triple modulo seven and any list of fewer than 22 complex linear readings on its witness space, a nonzero field escapes those readings and all their period translates. | [Optimal](SevenSites/Optimal.lean) |
| `SevenSites.seven_sites` | The 25 readings for the $(1,2,3)$ period lattice suffice. | [Sampling](SevenSites/Sampling.lean) |
| `SevenSites.arbitrary_labels` | This still works for any four or more gradient labels containing the full-Hessian label zero. | [Sampling](SevenSites/Sampling.lean) |
| `SevenSites.sharp_lower` | On that fixed $(1,2,3)$ lattice even 24 repeated linear readings miss a nonzero field. | [Lower](SevenSites/Lower.lean) |

To compare two fields, subtract them and use the union of their finite frequency sets. This turns uniqueness into the zero-data statements above. The standard quotient argument identifying every index-seven sublattice with a nonzero label direction is explained in [SEVEN.md](SEVEN.md). Lean quantifies over the directions directly.

### Inspect the data assumptions

For the 22 theorem, [Coordinates.lean](SevenSites/Coordinates.lean) defines the label by $x+y+z=r+7t$ with an integer $t$. [Shift.lean](SevenSites/Shift.lean) sets $G=\{0,1,4\}$ and $H=\{1,4\}$. The structure `SevenSites.Diagonal.ZeroSamples` in [TwentyTwo.lean](SevenSites/TwentyTwo.lean) requires all heights, all three first derivatives at $G$, and just the three mixed second derivatives at $H$. No pure second derivative appears.

For the 25 theorem, [Characters.lean](SevenSites/Characters.lean) uses $x+2y+3z$. The structure `SevenSites.ZeroSamples` in [Sampling.lean](SevenSites/Sampling.lean) requires all heights, all slopes at the chosen labels and the six independent second derivatives at zero.

## How the proofs fit together

### The 22-reading proof

1. **Separate period characters.** In [Groups.lean](SevenSites/Groups.lean), subtracting a translated copy eliminates an unwanted character. This works for arbitrary finite real frequencies. The displacement and table bounds in [Coordinates.lean](SevenSites/Coordinates.lean) put each occupied group in a finite universe of 82 relative positions.
2. **Check every possible support.** In [Exclusion.lean](SevenSites/Exclusion.lean), a weighted distance inequality forbids groups that cannot fit together. [CaseTree.lean](SevenSites/CaseTree.lean) proves that a verified tree covers all admissible supports. [Coverage.lean](SevenSites/Coverage.lean) supplies a particular tree and a kernel-checked proof. It makes 914 binary splits, uses 3,666 weighted exclusions and has 915 leaves.
3. **Check the 406 containing matrices.** In [Modular.lean](SevenSites/Modular.lean), the candidate left inverses are verified modulo 29 at the seventh root 7. A vanishing complex determinant with integer-polynomial entries would be divisible by the cyclotomic polynomial. Its reduction would vanish too. The determinant used in this argument is the determinant of a square product with a lifted left inverse. [Catalog.lean](SevenSites/Catalog.lean) transfers independence to subsets. [Ranks.lean](SevenSites/Ranks.lean) supplies the matrix data and checked proofs.
4. **Return to measurements.** [Shift.lean](SevenSites/Shift.lean) removes the common origin by triangular operations. [TwentyTwo.lean](SevenSites/TwentyTwo.lean) connects the resulting system to the derivatives of the original field.

[make_shapes.py](make_shapes.py) produces the two large certificate files. The files are included so that building Lean requires no Python search. Lean reduces the checker propositions in its kernel. The certificates can be treated as untrusted input.

### The 25-reading proof

* [Geometry](SevenSites/Geometry.lean) bounds the occupied slots and the number of double switches. [Packets](SevenSites/Packets.lean) proves the eight-corner algebra.
* [Interpolation](SevenSites/Interpolation.lean) uses a repeated polynomial root. [Block](SevenSites/Block.lean) proves injectivity for each real Fourier group.
* [Characters](SevenSites/Characters.lean), [Folding](SevenSites/Folding.lean), [Readings](SevenSites/Readings.lean) and [Spectrum](SevenSites/Spectrum.lean) link the finite groups to actual samples, without assuming that the input was already organized by orbit.
* [Calculus](SevenSites/Calculus.lean) and [Sampling](SevenSites/Sampling.lean) supply the ordinary-derivative version.

### The linear obstructions

[Index.lean](SevenSites/Index.lean) supplies proposed offsets for the nonzero triples modulo seven. Lean counts distinct allowed frequencies itself. In [Optimal.lean](SevenSites/Optimal.lean) the period character is common to the witness waves, translation of coefficients agrees with translation of the field, and a nonzero kernel vector synthesizes a nonzero field. [Tight.lean](SevenSites/Tight.lean) and [Lower.lean](SevenSites/Lower.lean) give the 25-column obstruction on the fixed second lattice.

## Scope of verification

The build and both checker invocations in [REPRODUCE.md](REPRODUCE.md) succeeded on 25 project modules including the root. The printed dependencies of the headline theorems are `propext`, `Classical.choice` and `Quot.sound`. No admitted proof, project-specific axiom or native decision procedure is used.

The following results have their own evidence outside this formalization.

- The square-integrable extension, density theorems and path results have written arguments.
- The minimum of 25 over the **entire nested full-Hessian class** also uses a short exclusion for other lattices in [SEVEN.md](SEVEN.md).
- The classification of all 945 schedules and the alternative directional rule use exact Python checks. The Lean proof covers the simpler Cartesian 22 schedule.
- The sharp noise comparison, including the small improvement from moving one reading, is [computer-assisted](NOISE.md).
- The sparse Hessian classifications with unrestricted period size are checked by [verify_curvature.py](verify_curvature.py).
- The example reconstructions use floating-point arithmetic and synthetic data.

An accepted Lean statement can still formalize a different model than a reader intended. The explicit channel definitions above are the first place to check. The formalization makes no claim about real molecules, measurement costs outside the stated model, or publication priority.
