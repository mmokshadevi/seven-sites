# Reproducing the results

Use the repository root as the working directory. The supplied synthetic data have no external dataset dependency. No model, GPU or network is needed for the numerical checks after installing NumPy. Keep Python assertions enabled.

## Exact checks in Python

These commands use the Python standard library. Python 3.10 or later is recommended.

```sh
python verify_seven.py
python verify_curvature.py --full
python make_shapes.py
```

| Check | What to look for |
|---|---|
| All period-seven lattice directions | 57 distinct kernels. Only the body-diagonal type can attain 22. |
| Geometry of $(1,1,1)$ | 7,365 centers and 79 maximal patterns |
| Geometry of $(1,2,3)$ | 4,768 centers and 35 maximal patterns |
| Cartesian placement test | 546 successes out of 945, with 28 symmetry representatives |
| Prime specializations | Every listed working pattern passes the stated rank tests. Each rejected symmetry representative has a legal singular square with a determinant certificate. |
| Hessian patterns | Maximal indices 7, 20, 36 and 48 for one, two, three and four selected classes |
| Three Hessian labels modulo 36 | 103 singular triples among 595 containing 0. The best inverse gain occurs at 0,3,9 up to the stated symmetries. |
| Lean data | Both generated files match the checked-in certificates. |

Without `--full`, the curvature script skips the two largest lattice searches and the exhaustive comparison of three-label choices. The script `make_shapes.py` compares the generated Lean source with the repository. Add `--write` only if you intend to regenerate those two files in place.

## Noise and reconstruction

Install NumPy in your chosen Python environment, then run

```sh
python verify_noise.py
python reconstruct_curvature.py 7 14 21 28 35 42 49 56
```

The first command verifies [NOISE.md](NOISE.md). Numerical linear algebra proposes witnesses. Integer residuals and rational bounds decide the reported inequalities. The verifier also tests one common 22-frequency block on the two finalist schedules. Its main result separates the simple rule's gain in $(35.479,35.481)$ from the Cartesian winner's gain in $(35.474,35.476)$.

The second command is an independent, floating-point reconstruction from synthetic real samples. It prints a CSV, with a fixed seed of 20261222. [The recorded run](results/reconstruction.csv) used Python 3.12.10 and NumPy 2.5.5. Last digits will vary by platform and numerical libraries. With no arguments the default sizes are 7, 14, 21, 28 and 42. Larger cubes use more memory.

| CSV design | Pattern |
|---|---|
| full | 25 readings with a full Hessian at label 0 |
| small | The 22-reading full-Hessian variant tested only on the side-seven cube |
| simple | The Lean-checked Cartesian 22 rule |
| best | The same rule with one $yz$ entry moved from label 1 to label 0 |
| sensitive | A working schedule with large amplification, using slopes 0,1,2 and omissions 0,0,2 |

The columns `max_gain` and `max_block_condition` describe the largest values observed on the finite test cube. The sharp worst-case noise comparison requires the continuous-frequency argument. The two error columns measure relative coefficient error and maximum absolute error at eight off-grid locations.

## Lean

The project pins Lean and mathlib to **v4.37.1**. The mathlib revision in the [manifest](lake-manifest.json) starts with `58f6e1abecd1`. With a normal Lean installation managed by Elan, use

```sh
lake exe cache get
lake build SevenSites
lake env lean SevenSites.lean
```

The first step obtains prebuilt mathlib dependencies and needs network access and disk space. The build does not invoke Python. To spread the larger checks out on a machine with limited RAM, build `SevenSites.Optimal` and then `SevenSites.TwentyTwo` before the root. The release was checked with one Lean worker and a populated dependency cache.

The root file prints the logical dependencies for the main declarations. To replay project declarations with the checker tools from the tested Lean distribution, use

```sh
lake env leanchecker --verbose SevenSites
lake env leanchecker-paranoid --verbose SevenSites
```

Both replays succeeded for the 25 project modules, including the root. This is a replay of project declarations against the imports. It does not claim that every external dependency was reverified from a bare kernel. See [PROOFS.md](PROOFS.md) for the theorem map and limits.

## Paper and interactive guide

The [PDF](Seven-sites.pdf) and [diagram](Seven-sites.png) are already built. The editable sources are in [paper](paper). To render them, install ReportLab and the DejaVu Sans, Serif and Sans Mono TrueType families, including the bold and italic faces used in the paper. ReportLab 4.4.9 was used here. If standard font directories do not contain the files, set `DEJAVU_DIR` to the directory that does. The diagram script additionally uses Poppler's `pdftoppm` on the command path.

```sh
python paper/build.py
python paper/share.py
```

The first command writes `Seven-sites.pdf` in the repository root unless you supply a different file path in `SEVEN_PDF`. The second writes `Seven-sites.png`. Font versions and PDF tools can change exact layout and rasterization.

The [interactive guide](The-unseen-wave.html) is self-contained HTML, CSS and JavaScript. Download or clone the repository and open that file in a browser. Its controls work offline. The PDF and Python download links use adjacent files. Links to the online literature and repository require a connection. Changing the controls displays the analytical rules or precomputed values, without executing the Python verifiers.
