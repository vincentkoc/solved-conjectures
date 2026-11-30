# Mixed sumsets with a fixed menu of summands

In a finite group \(G\) of order \(N\), write the operation additively and sample \(B\) uniformly from all \(b\)-element subsets. For an \(a\)-element set \(A\), the number of representations of \(z\) in \(B+A\) is
\[
 r_{B,A}(z)=|\{x\in B : z=x+y\text{ for some }y\in A\}|.
\]
Let \(\mu_{B,A}\) be the distribution of this count over all \(z\in G\). Suppose \(N,a,b\to\infty\) and \(ab/N\to\lambda\ge0\). For any prescribed menu \(\mathcal A\) of \(a\)-sets and any \(\varepsilon>0\), there exist \(c,C>0\) such that eventually
\[
 \Pr[\exists A\in\mathcal A:
 d_{\rm TV}(\mu_{B,A},\operatorname{Pois}(\lambda))\ge\varepsilon]
 \le C|\mathcal A|e^{-cb}.
\]
Thus \(\log(1+|\mathcal A|)=o(b)\) suffices for convergence in probability uniformly over the entire menu, including a summand chosen after observing \(B\). In particular the densities \(|B+A|/N\) converge simultaneously to \(1-e^{-\lambda}\). The group can be noncommutative, with \(B\) on the left. [Group law](mixed-sumset-profiles/Green51MixedSumsetFrequencies.lean) · [Order of the summands](mixed-sumset-profiles/Green51CrossSumIncidences.lean)

## An exponential menu can fail on every sample

For each \(r\ge0\), let \(b=2^{r+1}\) and take \(G=\mathbb F_2^{b+1}\times\mathbb F_2^r\). There is a fixed menu of fewer than \(2^{b+1}\) linear subspaces, each of size \(N/b\), such that **every** \(b\)-set \(B\) admits an \(A\) in the menu with \(|B+A|\le N/2\). At \(\lambda=1\) the predicted density is \(1-e^{-1}>1/2\). The formal histogram statement gives a fixed total-variation discrepancy of at least \((1/2-e^{-1})/2\). [Finite obstruction](mixed-sumset-profiles/Green51ExponentialTemplateObstruction.lean) · [Exceptional fraction equal to one](mixed-sumset-profiles/Green51MixedSumsetEntropyThreshold.lean)

Use the menu \(\ker f\times\{0\}\) over all nonzero linear forms \(f\) on the first \(b+1\) coordinates. The first coordinates of \(b\) labels span a proper subspace. Choose \(f\) annihilating this span. Then \(B+A\) lies in the half-space \(\ker f\times\mathbb F_2^r\). [Annihilating functional](mixed-sumset-profiles/Green51AdaptiveTemplateHyperplanes.lean)

## Incidence proof

For each \(z\), \(r_{B,A}(z)\) counts the sample points in \(z-A\), a prescribed set of size \(a\). Its expected binomial moment of order \(j\) is
\[
 \binom aj\binom bj\big/\binom Nj \ \longrightarrow\ \lambda^j/j! .
\]
Finite Bonferroni bounds give the Poisson limit for each atom. Exchanging one sampled label changes an atom count of the empirical histogram by at most \(2a\). The uniform-slice exponential moment bound therefore gives exponential concentration, and finitely many atoms control total variation at any fixed accuracy. A union bound accounts for the choice of \(A\). [Factorial moments](mixed-sumset-profiles/Green51IncidenceSliceMoments.lean) · [Marginal limit](mixed-sumset-profiles/Green51HypergeometricAtomLaw.lean) · [Exchanges](mixed-sumset-profiles/Green51IncidenceHistogramExchanges.lean) · [Total variation](mixed-sumset-profiles/Green51PrescribedHistogramVariation.lean)

More generally the proof applies to incidence systems with \(M>0\) rows, each of size \(a\) in an \(N\)-point pool. If any one label occurs in at most \(c\) rows and \(bc/M\) stays bounded, the same exponential menu estimate holds. No restriction on pairwise overlaps of rows is required. [Incidence-system theorem](mixed-sumset-profiles/Green51SimultaneousIncidenceLaws.lean)

Bollobás, Janson and Riordan study the choice of translates for efficient covers of a group. The present sampling law concerns the distribution of representation counts under a uniform fixed-size translating set. The notebook's same-summand theorem uses matching counts for \(B+B\). [On covering by translates of a set](https://arxiv.org/abs/0910.3815) · [Same-summand Poisson law](UNIFORM-POISSON-HISTOGRAM.md)

Finite checks verified 1,137 exact atom-count identities across the cyclic group of order eight, the binary cube of order eight and the noncommutative group \(S_3\). The obstruction held for all 28 two-element samples in its eight-element example and all 635,376 four-element samples in its 64-element example. The original Green 51 worst-case affine-dimension question remains open.

Independent qualification checked 476 notebook source hashes and 479 kernel objects. There were 455 prior dependency-closed receipts and 24 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 57 new declarations and 1762 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MixedSumsetEntropyThreshold
~~~
