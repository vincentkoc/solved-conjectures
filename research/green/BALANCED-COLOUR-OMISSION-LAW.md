# The distribution of omitted sums across a balanced colouring

Let \(N=2^n\). Partition \(\mathbb F_2^n\) uniformly into \(L=L_n\) labelled colours \(C_i\) with prescribed sizes. The first \(N\bmod L\) colours receive \(\lfloor N/L\rfloor+1\) points and the rest receive \(\lfloor N/L\rfloor\). Suppose \(1\le L\le N\) eventually, with \(L\ge1\) in every dimension, and
\[
  N/(2L^2)-\log(N-1)\longrightarrow t,\qquad \lambda=e^{-t}.
\]
For one sampled partition, let \(h_b\) be the fraction of colours whose sumset \(C_i+C_i\) misses exactly \(b\) nonzero directions. Every nonempty colour represents zero. The expected total variation distance from the empirical distribution \(h\) to \(\operatorname{Poisson}(\lambda)\) tends to zero. Thus the probability that this distance exceeds any fixed positive tolerance also tends to zero. The distance includes the full Poisson tail beyond the largest possible number of omissions. [Empirical law](balanced-colour-omission-law/Green53BalancedHistogramLaw.lean.in) · [Total variation and normalization](balanced-colour-omission-law/Green53EmpiricalProbabilityMass.lean.in) · [Literal sumsets](balanced-colour-omission-law/Green53LiteralOmissionCounts.lean.in)

In particular, the proportion of colours satisfying \(C_i+C_i=\mathbb F_2^n\) tends in mean square to \(\exp(-e^{-t})\). At \(t=0\) about \(1/e\) of the colours cover the entire cube. Each such colour supplies the whole ambient affine space as a codimension-zero witness in Green's question. Every real \(t\) occurs for the integer schedule obtained by rounding down \(\sqrt{N/[2(\log N+t)]}\) and keeping at least one colour. The formula for the schedule applies once \(\log N+t>0\). Green 53 asks for a guarantee over arbitrary partitions. [Covering colours](balanced-colour-omission-law/Green53CompleteColourFrequency.lean.in) · [Affine witness](balanced-colour-omission-law/Green53ZeroCodimensionWitness.lean.in) · [Integer schedules](balanced-colour-omission-law/Green53RealizedSingleWindows.lean.in) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.53)

For any fixed \(r\ge1\), choose \(r\) labelled colours before sampling. Their labels may vary with \(n\). Every event on their marked grid of omitted directions has a probability within \(o(1)\) of its probability under independent Bernoulli marks of density \(\lambda/(N-1)\), including events that vary with \(n\). In that comparison model the row counts are independent binomials. The one- and two-colour laws therefore determine the first two moments of each empirical frequency. Summing the overlap with the Poisson law over successively larger finite sets of bins gives the total variation conclusion without assuming independence across all \(L\) colours. The [whole-grid omission law](BALANCED-OMISSION-PROCESS.md) uses the later window centered at \(\log(L(N-1))\), where the combined number of missing pairs stays bounded. [Selected colours](balanced-colour-omission-law/Green53SelectedOmissionProcess.lean.in) · [Binomial factorization](balanced-colour-omission-law/Green53IndependentColourCounts.lean.in) · [Histogram overlap](balanced-colour-omission-law/Green53HistogramOverlapLimit.lean)

Godbole, Lim, Lyzinski and Triantafillou used Poisson approximation for random additive bases. Christofides, Markström and Savvidou studied diameter thresholds for random Cayley graphs with independently selected generators. The fixed-size random generator model is also classical. Here the labelled colour classes come from one partition and have fixed, possibly unequal quotas. The Open Math Agents reduction for Green 53 translates a parity-check witness into a coset. [Random additive bases](https://arxiv.org/abs/1110.1745) · [Random Cayley graphs](https://arxiv.org/abs/2605.29457) · [Fixed-size generators](https://dmtcs.episciences.org/en/articles/588) · [Parity-check reduction](https://github.com/lefttosolve2/open-math-agents/pull/69968)

Exact enumeration checked 16,029 balanced partitions in seven small cases, including unequal quotas. Two colours on 16 points give four different histograms among 12,870 assignments. A uniformly chosen colour covers all 16 points with probability \(112/143\) in that finite example. The enumeration checked the sumset counts, their first two factorial moments and the total variation overlap identity.

## Replay

Use the [affine multiplicity replay instructions](AFFINE-SUM-MULTIPLICITY.md#replay) to prepare the pinned Formal Conjectures environment and the TCSlib checkout. From the Formal Conjectures checkout, run

~~~sh
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules \
  Green53BalancedHistogramLaw Green53LiteralOmissionCounts \
  Green53RealizedSingleWindows Green53ZeroCodimensionWitness
~~~
