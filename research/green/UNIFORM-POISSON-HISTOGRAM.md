# Poisson representation counts on the uniform size slice

Let \(N=2^n\) and choose an \(s\)-element subset \(A\) of \(\mathbb F_2^n\) uniformly. For each \(a\) record \(K_A(a)=\lfloor|A\cap(a+A)|/2\rfloor\). At a nonzero \(a\) this is the number of unordered pairs in \(A\) summing to \(a\). At zero the recorded value is \(\lfloor s/2\rfloor\). Give each of the \(N\) directions weight \(1/N\).

Suppose \(n,s\to\infty\), \(s\le N\), and \(s^2/(2N)\to\lambda\ge0\). The resulting empirical distribution converges in probability in total variation to the Poisson law of mean \(\lambda\). For every fixed \(\varepsilon>0\) the fraction of subsets at total variation distance at least \(\varepsilon\) is eventually at most \(C\exp(-cN/s)\) for some \(c,C>0\). The theorem allows any sequence of dimensions and sample sizes satisfying these assumptions. [Total variation bound](uniform-poisson-histogram/Green51EmpiricalTotalVariation.lean) · [Uniform finite-event bound](uniform-poisson-histogram/Green51SlicePoissonHistogram.lean)

Consequently \(|A+A|/N\) converges in probability to \(1-e^{-\lambda}\). In dimension \(2m+j\), sampling \(c2^m\) points gives \(\lambda=c^2/2^{j+1}\) for fixed integers \(j\ge0\) and \(c\ge1\). The smallest integer power of two at least \(\sqrt N\) gives density \(1-e^{-1/2}\) in even dimensions and \(1-e^{-1}\) in odd dimensions. [Ordinary sumset](uniform-poisson-histogram/Green51SliceSumsetDensity.lean) · [Both parities](uniform-poisson-histogram/Green51CriticalSliceExamples.lean)

Translation by a nonzero \(a\) partitions the group into \(N/2\) pairs. A specified collection of \(r\) pairs belongs to the sample with probability \(\binom{s}{2r}/\binom{N}{2r}\). Hence
\[
 \mathbb E\binom{K_A(a)}r
 =\binom{N/2}{r}\frac{\binom{s}{2r}}{\binom{N}{2r}}
 \longrightarrow \frac{\lambda^r}{r!}.
\]
The notebook's factorial-moment inversion gives the one-direction law. Exchangeability then gives each empirical atom's limiting mean. The difference of two consecutive even-threshold popular-layer counts gives each atom exactly, including the zero direction. Applying the preceding concentration bound on a finite initial range and bounding the Poisson tail gives the whole law on one common event. The proof needs no independence across directions. [Matching moments](uniform-poisson-histogram/Green51UniformMatchingMoments.lean) · [Slice concentration](UNIFORM-SLICE-CONCENTRATION.md)

The Poisson approximation for sparse collisions is classical. Arratia, Goldstein and Gordon give the independent-draw birthday example, while the calculation here samples a subset without replacement. An independent count on all 65,536 subsets of the four-dimensional cube checked the unnormalized matching-moment formula for every size, nonzero direction and moment order from zero to eight, giving 2,295 exact comparisons. [Arratia, Goldstein and Gordon, Example 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf)

Green 51 asks for the affine dimension guaranteed in the sumset of an arbitrary set of a prescribed density. The distribution above concerns a uniform random set. [Pinned Green 51 problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Independent qualification checked 453 notebook source hashes and 456 kernel objects. There were 332 prior dependency-closed receipts and 124 fresh checks, including both pinned host modules and the literal comparison. The 13 new modules matched independently compiled objects byte for byte. All 49 new declarations and 1659 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalSliceExamples
~~~
