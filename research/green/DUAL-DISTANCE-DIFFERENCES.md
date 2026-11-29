# Median Hamming differences for dense bases

Fix \(K\) ordered linear coordinate systems \(b_i\) on \(\mathbb F_2^n\). In each system remove a closed Hamming ball of radius \(\lfloor n/2\rfloor\), with an arbitrary centre. Write \(P_b(c,y)\) for the fraction of \(x\) such that both \(x\) and \(x+y\) survive. For every \(\varepsilon>0\) there are integers \(d,N\) such that, whenever \(n\ge N\) and no nonempty set of at most \(d\) coordinate functionals across the systems sums to zero,
\[
\left|P_b(c,y)-\prod_{i=1}^K
\left(\frac12-\frac1\pi\arcsin\sqrt{\frac{|b_i y|}{n}}\right)\right|<\varepsilon
\]
simultaneously for every centre tuple \(c\) and every shift \(y\). Here \(|b_i y|\) is Hamming weight. This permits dense coordinate changes and arbitrarily slow growth of the least relation size. [Uniform profile](dual-distance-differences/Green53DualMedianShifts.lean) · [Earlier sparse-row theorem](DIRECTIONAL-HAMMING-PAIRS.md)

For a uniform ordered tuple of \(K\) bases, each of the following conclusions holds outside a fraction at most \(2^{1-\lfloor n/4\rfloor}\) of tuples for all sufficiently large \(n\), with \(K,\varepsilon\) fixed.

- The displayed profile holds for every \(c,y\).
- There is a fixed \(\eta>0\) such that erasing any further set of at most \(\eta 2^n\) points leaves at most \(K\exp(\varepsilon n)\) missing shifts, uniformly over centres.
- There is a fixed \(\rho>0\) such that at most a fraction \(2K\exp(-\rho n)\) of shifts admit any centre tuple with \(|P_b(c,y)-4^{-K}|\ge\varepsilon\). This frequency concerns the complement of the original balls.

[Exceptional bases and erasures](dual-distance-differences/Green53RandomMedianCounts.lean) · [Exceptional shifts](dual-distance-differences/Green53DualRandomFrequencies.lean)

Averaging characters of the binary cube identifies all joint moments below the shortest relation with the corresponding moments of independent signs. A Taylor remainder then gives quantitative control of the characteristic function, including singular limiting covariances. The Gaussian wedge formula gives each angular factor. A binomial tail estimate controls shifts whose coordinates have atypical weight in some basis. The connection with bounded independence and halfspaces is classical. [Moment comparison](dual-distance-differences/Green53DualMomentMatching.lean) · [Characteristic functions](dual-distance-differences/Green53DualCharacteristicComparison.lean) · [Binomial tails](dual-distance-differences/Green53MedianBinomialTails.lean) · [Diakonikolas et al.](https://arxiv.org/abs/0902.3757) · [Gopalan et al.](https://arxiv.org/abs/1001.1593) · [Bazzi](https://arxiv.org/abs/1408.5681)

Finite checks compared 702 moments below the shortest relation for 140 small basis tuples. Green's unrestricted finite-colouring question remains open. [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

The independent qualification covered 129 notebook sources, 18 newly built modules, 54 new named declarations and 131 kernel checks including inherited checks. All 474 distinct axiom reports used only the standard axioms.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53DualRandomFrequencies
~~~
