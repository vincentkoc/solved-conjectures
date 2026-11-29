# Pair counts outside median Hamming balls

Fix \(K\) invertible linear maps \(b_i\) of the binary \(n\)-cube. Suppose their \(Kn\) row parities are distinct and the maximum number of rows using any one input coordinate is \(o(\sqrt n)\). In chart \(i\), remove a closed Hamming ball of radius \(\lfloor n/2\rfloor\) with an arbitrary centre. Write \(A\) for the points left. If \(u_i=|b_i y|/n\), with \(|\cdot|\) denoting Hamming weight, then

\[
2^{-n}|\{x:x,x+y\in A\}|=
\prod_{i=1}^K\left(\frac12-\frac{\arcsin\sqrt{u_i}}{\pi}\right)+o(1).
\]

The error is uniform in all centres and every shift \(y\), including \(u_i=0\) or \(1\). For each fixed tolerance \(\varepsilon>0\), at most \(O_{K,\varepsilon}(2^n/n)\) shifts have a pair frequency differing from \(4^{-K}\) by at least \(\varepsilon\) for *any* choice of centres. [Uniform profile](directional-hamming-pairs/Green53UniformMedianDifferences.lean) · [Typical shifts](directional-hamming-pairs/Green53TypicalMedianShifts.lean)

## How many differences can disappear?

Delete any further \(o(2^n)\) points and call the surviving set \(B\). For each fixed \(\delta>0\), every direction missing from \(B+B\) eventually satisfies \(|b_i y|>(1-\delta)n\) in at least one chart. For every fixed \(\varepsilon>0\) and all sufficiently large \(n\), at most \(K\exp(\varepsilon n)\) directions are missing, uniformly over the centres. Each erased point destroys at most two starts of a prescribed pair. The exponential moment of the number of zero bits bounds the size of the remaining antipodal caps. [Location of holes](directional-hamming-pairs/Green53MedianAntipodalHoles.lean) · [Counting the holes](directional-hamming-pairs/Green53MedianHoleCounts.lean)

## Why the angular factor appears

For a fixed shift, split each chart's rows according to whether their parity changes under that shift. Their normalized variances are \(u_i\) and \(1-u_i\). The correlated central limit theorem gives the joint Gaussian limit. In one chart, both points surviving corresponds to a planar wedge. Its Gaussian mass gives the displayed factor, including the two singular endpoints. Compactness makes the estimate uniform, and the binomial variance controls atypical shifts. The one-chart factor is the classical Gaussian sign formula used in the noise stability of majority. Green's unrestricted finite-colouring problem remains open. [Row covariance](directional-hamming-pairs/Green53PairedFrameGram.lean) · [Wedge integral](directional-hamming-pairs/Green53GaussianWedgeLaw.lean) · [O'Donnell, chapter 5](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

Finite checks compared 215,808 direct point tests with their split-score versions across 1,296 choices of centres and shifts. The independent Lean audit covered 95 notebook sources, 18 newly built modules and 64 declarations in those modules. All 378 printed axiom reports used only the standard axioms.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53TypicalMedianShifts
```
