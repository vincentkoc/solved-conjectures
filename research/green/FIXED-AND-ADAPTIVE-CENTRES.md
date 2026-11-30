# How much a translate cover expands, and the cost of choosing it in advance

Let \(A\) be uniform among the \(k=\lfloor\sqrt{|G|}\rfloor\)-element subsets of a finite abelian group. Fix \(0<d<1/2\). For every sufficiently large \(k\), with probability at least \(1-2/k\), **every** cover \(A+T=G\) satisfies
\[
 |T+S|>d k\log k \qquad\text{for every } S\subseteq G \text{ of size at least }k.
\]
The sets \(T,S\) may both be chosen after seeing \(A\). This raises the previous lower coefficient from \(1/4\) to \(1/2\). Combined with the all-group upper bound, the least such mixed sumset lies in \((\lfloor d k\log k\rfloor,\lfloor b k\log k\rfloor]\) with failure at most \(2/k+4k^{1-a}\), for \(1<a<b\). The leading coefficient for this adaptive minimum remains open. [Half-coefficient bound](Green39HalfExpansion.lean) · [Window and source equivalence](Green39HalfExpansionConsequences.lean) · [All-group upper bound](ABELIAN-TRANSLATE-COVER-WINDOW.md)

If the centres must be fixed before sampling, the first-order cost is exact. For any fixed \(0<c<1\), let \(t_c(G,k)\) be the least integer \(m\) for which some **single** \(T\) of size at most \(m\) satisfies \(\Pr_A(A+T=G)\ge c\). Along every family of finite abelian groups whose orders tend to infinity,
\[
   \frac{t_c(G,k)}{k\log k}\longrightarrow 1.
\]
In Green 39 the existential over \(T\) is inside the event, and the budget is \(100k\). Requiring its witnesses to expand all test sets as above preserves that limit-one assertion. Its truth remains open. [Fixed-confidence limit](Green39FixedConfidenceThreshold.lean) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

## From a prescribed set of centres to every adaptive witness

Write \(N=|G|\), \(0<k<N\), and \(1\le m\le N\). For every prescribed \(T\) of size at most \(m\), the uniform \(k\)-subset model satisfies
\[
 \Pr_A(A+T=G)
 \le (N+1)\exp\!\left(-\frac{N}{m}(1-k/N)^m\right).
\]
In the independent \(p\)-sampling model, hitting every translate of \(-T\) has probability at most \((1-(1-p)^m)^{N/m}\) for \(|T|=m\). This Bernoulli estimate is in Bollobás–Janson–Riordan, Remark 4.3, where the authors credit Newman's Lemma 1. We verify the real-exponent bound by successive applications of Hölder's inequality to a single binary coordinate. Each coordinate appears in exactly \(m\) translate events. A uniform slice at the integral mean \(k=Np\) has binomial mass at least \(1/(N+1)\), by the ratio of successive masses. Enlarging \(T\) to \(m\) elements only increases its coverage probability. [Newman (1967)](https://doi.org/10.1307/mmj/1028999851) · [Bollobás–Janson–Riordan, Remark 4.3](https://arxiv.org/pdf/0910.3815#page=10) · [Read-\(k\) inequalities](https://arxiv.org/abs/1205.1478) · [Finite slice bound](Green39NewmanSliceTail.lean)

For \(0<d<a<1\) and \(|T|\le\lfloor d k\log k\rfloor\), the probability is at most \(\exp(5\log k-k^{1-a}/\log k)\) at the critical scale, uniformly in \(G\) and \(T\). In particular it is at most \(1/k\) eventually. This excludes fixed centres below coefficient one at every fixed positive confidence. The matching upper side follows from the fixed pair constructed in the preceding notebook result. [Prescribed-cover rates](Green39PrescribedCoverRates.lean) · [Fixed upper witnesses](Green39AbelianCriticalBlocks.lean)

For a cover selected after sampling, small \(|T+S|\) and bounded off-diagonal representation counts give short \(U\subseteq S\) and \(V\subseteq T\) with \(A+U+V=G\). The two-list compression proved earlier gives a family of possible \(U+V\) of log-cardinality at most \(4000\sqrt{k}(\log k)^5\). The preceding fixed-centre estimate beats this cost whenever one can take \(d<a<1/2\). The atypical representation counts and the union bound each contribute at most \(1/k\). In the original \(100k\) budget, both signed doubling ratios of any full cover exceed \((d/100)\log k\) on the same event, by testing \(S=T\) and \(S=-T\). [Compression](UNIFORM-TRANSLATE-EXPANSION.md) · [Catalogue bound](Green39CompressedCoverProbability.lean) · [Exponent estimate](Green39NewmanExponent.lean) · [Signed doubling](Green39ExpandingSourceWitness.lean)

## Verification and attribution

The finite Hölder argument, individual hit probabilities and modal-slice calculation are available independently. Burntgogi's formalization treats the separate \(1.01k\) assertion. The source audit checked the DeepMind issue and pull requests, Left to Solve and Open Math Agents. [Two-point inequality](Green39TwoPointHolder.lean) · [Product bound](Green39RegularReadFamilies.lean) · [Bernoulli translates](Green39BernoulliTranslateBound.lean) · [Modal slice](Green39ModalSliceMass.lean) · [Uniform transfer](Green39BernoulliSliceComparison.lean) · [Burntgogi](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595)

Lean 4.33.1 checked 15 new modules with 25 named axiom reports. A further 66 modules supplied 124 dependency-closed reports. Eight additional reports accompanied the direct comparison with the pinned upstream declaration and the two quantifier orders. All reports used standard axioms. After a change to the live upstream checkout, the audit checked 282 upstream sources and 1,405 object components. Thirteen new modules had import closures independent of those upstream project objects. The other two new modules were replayed against the recovered pin. Exact integer enumeration checked 4,157 fixed sets of centres across 15 group presentations, 2,840,068 sample–centre pairs and 33,568 Bernoulli and fixed-slice comparisons apiece. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
