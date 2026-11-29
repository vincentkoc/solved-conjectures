# How often a one-hole sumset has another root

Let \(H\) be a binary hyperplane of order \(h=8m\). Write \(N(h,k)\) for the number of \(k\)-subsets \(B\subseteq H\) with one missing nonzero sum direction for which the square of the row pair \(\{0\},B\) has two roots in distinct translation orbits. For each fixed \(c<(\log 2)/4\) and all sufficiently large \(k\), simultaneously for every feasible \(h\),
\[
  N(h,k)e^{ck}\le \binom{h/2}{k}2^k .
\]
The right side is the number of \(k\)-sets avoiding a single prescribed nonzero sum direction. The cutoff in \(k\) is independent of \(h\). [Uniform estimate](uniform-root-scarcity/Green51DiscountedRootCounts.lean) · [Two-orbit interpretation](dense-root-count/Green51DistinctRootOrbits.lean)

Suppose \(0<k\le h/2\) and \(k^2\ge 2(1+\varepsilon)h\log h\) eventually, for fixed \(\varepsilon>0\). Among all rows with exactly one missing direction the proportion admitting a second orbit is eventually at most \(e^{-ck}\). No larger exponent works throughout this range. At \(k=h/2\) that proportion exceeds \(e^{-ck}\) eventually for every \(c>(\log 2)/4\). [Conditional estimate and sharpness](uniform-root-scarcity/Green51SharpConditionalScarcity.lean) · [Half-size rate](DENSE-ROOT-COUNTS.md)

The finite estimate is
\[
  N(h,k)\le (k+1)^{2\lfloor\sqrt k\rfloor+8}
              \binom{h/2}{k}\,2^{\lfloor3k/4\rfloor}
      \qquad (0<k\le h/2).
\]
In a row with one missing sum, \(h\le k^2+1\), so encoding the smaller fibre and three forbidden directions costs only the displayed subexponential factor. [Finite bound](uniform-root-scarcity/Green51UniformSizeBudget.lean) · [Normalized logarithm](uniform-root-scarcity/Green51SubexponentialRootBudget.lean)

To see the factor \(2^{3k/4}\), let \(a\le d\) be the root fibre sizes, with \(ad=k\). Every pair in either fibre extends to a four-set with sum equal to the hole. A fibre of size five is impossible. Each such four-set would omit the same point, the sum of the five points plus the hole, so pairs through that point could never be completed. Hence \(a=4\) or \(a\ge6\). After fixing three independent forbidden directions, the larger fibre has at most \(\binom md8^d\) choices. When \(a=4\), taking all four copies of each selected block gives \(\binom md\le\binom{4m}{4d}\). When \(a\ge6\), the comparison follows from binomial monotonicity for \(k\le2m\), and \(\binom{4m}{k}\ge2^{4m-k}\) for \(2m\le k\le4m\). [Five-point obstruction](uniform-root-scarcity/Green51FivePointFibre.lean) · [Binomial comparisons](uniform-root-scarcity/Green51BlockBinomialBounds.lean) · [Profile bound](uniform-root-scarcity/Green51UniformTransversalProfiles.lean)

For the square-root terminology and the primitive-root construction of Abboud, Fischer, Safier and Wallheimer, see the preceding structural result. [Roots after one deletion](ONE-HOLE-ROOT-ORBITS.md) · [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SharpConditionalScarcity` in the pinned Formal Conjectures Lake environment.
