# Seven sites, twenty-two readings

A flat landscape and a mountain can look **exactly the same** from every corner of a grid, even to a sensor that measures height, slope and curvature. What is the smallest repeating set of measurements that prevents this?

[Read the illustrated paper](Seven-sites.pdf) · [Download the interactive guide](https://github.com/mmokshadevi/seven-sites/raw/main/The-unseen-wave.html) · [Check the proofs](PROOFS.md)

![A grid colored by the remainder of x+y+z modulo seven. Every label gets one height. Labels 0, 1, 4 get three slopes. Labels 1, 4 also get three mixed curvatures.](Seven-sites.png)

## The rule

Assume a field on three-dimensional space whose waves have frequency length **strictly below** $\sqrt{3}/2$ cycles per grid step. Place sensors on the integer lattice. Label each point $(x,y,z)$ by the remainder of $x+y+z$ on division by seven.

1. Measure the height at every site.
2. On labels **0, 1 and 4**, also measure the three components of the slope.
3. On labels **1 and 4**, also measure the three mixed curvatures $xy,xz,yz$. A mixed curvature tells you how a slope along one axis changes as you move along another.

That adds up to $7+9+6=22$ scalar readings per seven sites. Reading every independent entry everywhere would cost 70. The labels repeat over **the whole grid**. A single handful of seven nearby points cannot determine an arbitrary landscape.

**Twenty-two is sharp.** On every index-seven period lattice there is some group of at least 22 waves whose phases agree under all period shifts. Any list of 21 repeated scalar linear readings leaves a nonzero combination invisible. When a sensor must supply the entire curvature matrix at a gradient site, a different labeling gives a sharp cost of 25.

The main finite-sum results have [Lean proofs](PROOFS.md). The [mathematical note](SEVEN.md) explains the argument, the square-integrable extension and the exception for a small periodic cube.

## Try to break it

The boundary example is $\sin(\pi x)\sin(\pi y)\sin(\pi z)$. At every grid point at least one zero factor survives any two differentiations. The field still reaches 1 at the center of the first cube. Its eight frequencies lie exactly on the excluded sphere.

There is a second way to fail even inside the frequency limit. Keep the same 22-reading budget and choose the wrong labels. Of the 945 schedules studied, **546 work and 399 fail**. A simple test predicts which ones.

> If the three slope labels form an arithmetic progression modulo seven, all three mixed curvatures must be read at the middle label. Otherwise any two slope labels work for each mixed curvature.

The [interactive guide](The-unseen-wave.html) lets you change all 945 schedules, inspect hidden waves, and compare measurements along different paths. To run it offline with its companion files, [download the repository](https://github.com/mmokshadevi/seven-sites/archive/refs/heads/main.zip), extract it and open `The-unseen-wave.html`. The guide works in a browser without a server.

## What else is here?

| Question | Where to look |
|---|---|
| What changes if we move just one reading? | [Certified noise comparison](NOISE.md). Moving one $yz$ entry lowers the worst amplification slightly. Other placements can raise it above 6,700. |
| Can we reach the minimum sampling density with a fixed noise tolerance? | [A quantitative gap](STABILITY.md) for two spectral models, including irregular masks. |
| How rarely can we take a Hessian if all slopes are available? | [Paper, pages 14 to 21](Seven-sites.pdf#page=14). The first four sharp period bounds, then the limiting density. |
| What if samples follow paths instead of a grid? | [Paper, pages 24 to 28](Seven-sites.pdf#page=24). Even a third path with only heights can change what is identifiable. |
| What has been formally checked? | [Lean theorem map](PROOFS.md), [reproduction instructions](REPRODUCE.md) and [synthetic reconstruction data](results/reconstruction.csv). |
| Is the mathematics new? | [Literature review and open priority questions](LITERATURE.md). |

## A follow-up question

What happens if each sensor has its own sampling budget? In [Which sensors have to be fast?](https://github.com/mmokshadevi/sensor-rates) we investigate a question posed in 2001 about which combinations of sampling rates can be approached. Its interactive puzzle shows two systems with identical rate limits and completely different three-tick schedules.

## Where the question came from

[@mmokshadevi](https://github.com/mmokshadevi) noticed how few configurations in the [RD11E paper](https://arxiv.org/html/2610.38236v1) have a full curvature matrix compared with the number that have energy or force readings. That observation prompted a mathematical question about missing measurements. The proofs, formalization, searches and illustrations were developed with Astra in Codex. A second Codex conversation contributed a critique and a directional-derivative construction.

All numerical fields here are synthetic. The paper's counts inspired the question. No dataset samples were used. A real collection of molecular configurations has different geometry and no assumed sharp frequency cutoff.

This is an AI-assisted research note, open for independent review. **We have not established publication priority.** Earlier equivalent results, counterexamples and improvements to the bounds are welcome.

## Reuse

The original text, illustrations, numerical data and code in this repository are dedicated under [CC0 1.0](LICENSE). External works, software dependencies and [DejaVu fonts](paper/DejaVu-LICENSE.txt) retain their own terms.
