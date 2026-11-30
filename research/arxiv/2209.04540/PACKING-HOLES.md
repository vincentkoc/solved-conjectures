# Uniform holes in translational packings

Fix a bounded measurable nowhere-dense set $\Omega\subset\mathbb R^d$ of positive Lebesgue measure and a window radius $r>0$. There exists $\delta=\delta(\Omega,r)>0$ such that **every** radius-$r$ window contains an open $\delta$-ball disjoint from **every** translated copy in the packing. One radius works for all choices of window center and all translation sets whose distinct copies intersect in measure zero. The uncovered volume in each window is at least the volume of a $\delta$-ball. The Lean statement uses the sup norm on `Fin d → ℝ`, as in the pinned file. [Uniform hole and volume deficit](SpectralPackingUniformDeficit.lean) · [Original spectral question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2209.04540/SpectralSetsAndWeakTiling.lean)

Kolountzakis, Lev and Matolcsi give the qualitative non-tiling argument in §1.6. They distinguish proper translational tiling from weak tiling by a positive locally finite measure. Their Problem 7.1 asks whether such a set can be spectral in some dimension at least two. The uniform bound here concerns ordinary packings. Kolountzakis’s earlier packing-density theorem relates arbitrarily high packing densities to the existence of a tiling. [Spectral sets and weak tiling, §§1.6 and 7.1](https://arxiv.org/pdf/2209.04540) · [Packing near the tiling density, Theorem 1](https://arxiv.org/pdf/1606.02452)

## Where uniformity enters

Choose $R$ with $\Omega\subset B(0,R)$. A finite family of centers within distance $L$ of $z$ accounts for its cardinality times $|\Omega|$ in volume, and all these copies lie in $B(z,L+R)$. Hence the number of centers in each such window has a single upper bound independent of $z$ and the packing. Only centers within distance $r+R$ can meet the radius-$r$ window. [Local volume budget and uniform center count](SpectralPackingVolumeBudget.lean)

A single translate has a hole of uniformly positive size in every fixed-radius window. For nearby windows, cover the compact set of possible centers with a finite half-radius net. At each net point, nowhere denseness gives a ball missing the closure of $\Omega$ inside the smaller window. Take the minimum of those finitely many radii. Distant windows already miss $\Omega$. Iterate the single-translate result up to the packing’s uniform local count, putting the next hole inside the preceding one. The final radius depends on $\Omega$ and $r$ alone. [One translate](SpectralSingleUniformHole.lean) · [Finite families](SpectralFiniteUniformHoles.lean)

## Consequence for the proposed planar reduction

A positive-measure ball in the uncovered region contradicts the full-measure cover in `tilesByTranslation`. Thus every bounded measurable translational tile of positive volume has closure with nonempty interior. The theorem `NowhereDenseSpectralSet.Packings.original_iff` compares directly to the pinned spectral-existence statement. Every possible witness would be a spectral set that fails to tile properly. The existence question stays open. [Original tiling and spectral predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Analysis/Fourier/SpectralSets.lean)

DataCraftsmanAU’s proposed reduction asks in its first premise for a bounded measurable nowhere-dense planar translational tile of positive volume. The independently checked comparison proves `¬ OMA.R_NowhereDenseSpectralSet_exists_nowhereDense_spectralSet_R1.H1` against the contributor’s exact source at `839c6f8309e472559c99167f6df5dc20dedb548b`. The proof uses the packing obstruction for $d=2$. [Proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/129834) · [Frozen reduction source](https://github.com/DataCraftsmanAU/open-math-agents/blob/839c6f8309e472559c99167f6df5dc20dedb548b/reductions/NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R1.lean) · [Exact comparison](SpectralPackingOMAComparison.lean.in)

## Verification

Independent Lean 4.33.1 kernel replay rebuilt seven modules, including the original pinned statement, four local proof modules, the external reduction and the comparison. All eleven named results report only `propext`, `Classical.choice` and `Quot.sound`. With `runner` set to the absolute path of this notebook’s `scripts/replay-research`, the four notebook modules replay together in the pinned Lake environment.

```sh
lake env python3 "$runner" SpectralPackingUniformDeficit
```

To reproduce the additional comparison, save the linked frozen reduction as `SpectralOMAReduction.lean` alongside the four proof modules in a scratch directory. Its SHA-256 is `4b6a104407a0cd14a5c3d47a2d163f3ce5d0f704bab2f589a552af67f9531141`. Copy the comparison template to `SpectralPackingOMAComparison.lean` there. Inside the pinned Lake environment, prepend that scratch directory to `LEAN_PATH` and compile from it in the following order.

```sh
for module in SpectralPackingVolumeBudget SpectralSingleUniformHole SpectralFiniteUniformHoles \
    SpectralPackingUniformDeficit SpectralOMAReduction SpectralPackingOMAComparison
do
  lean -o "$module.olean" "$module.lean" || exit 1
done
```
