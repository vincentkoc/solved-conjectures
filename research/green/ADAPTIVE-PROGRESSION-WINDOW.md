# Covering by an adaptive arithmetic progression on cyclic primes

Let $p$ tend to infinity through primes, put $k=\lfloor\sqrt p\rfloor$, and choose $A$ uniformly among the $k$-subsets of $\mathbb Z/p\mathbb Z$. A direction $d\ne0$ succeeds at length $m$ when $A+d\{0,\ldots,m-1\}=\mathbb Z/p\mathbb Z$. Translating the progression does not change success. The direction may depend on $A$.

Write $m_c=\lfloor k(\log k-\log\log k+c)\rfloor$. The probability that **some** direction succeeds at $m_c$ tends to zero for $c<-\log 2$ and to one for $c>\log 8$. Thus the minimum covering length over all directions is $k(\log k-\log\log k)+O_{\mathbb P}(k)$. For every fixed natural $C$, an arithmetic progression of length $Ck$ fails with probability tending to one. On the upper side, the literal `Green39.proportionCoverable` at $m_c$ tends to one. The host asks for success with an unrestricted $100k$-point set. That question stays open.

At the larger length $\lfloor k(\log k+c)\rfloor$, the **fraction** of nonzero directions that succeed converges in probability to $\exp(-\exp(-c))$. The two fixed-threshold tail declarations give this convergence on the exact-size slice. Together with the [prescribed-template result](https://github.com/vincentkoc/solved-conjectures/pull/938), the adaptive result distinguishes two quantifiers at the same prime, sample size and budget. At $m_c$ with $c>\log8$, every prescribed template sequence has vanishing success probability, while a direction selected from the sample succeeds with probability tending to one.

## Argument

Mark a point when it belongs to the sample and its next $m$ sites along the direction are empty. For a nonempty sample, absence of marks is equivalent to covering. Independent occupation with density $s$ gives a mark probability $s(1-s)^m$ and expected mark count $r=ps(1-s)^m$.

For one direction, forcing a specified mark can only remove marks at other anchors. If the two windows intersect, one anchor is inside the other window, making the marks incompatible. Otherwise the two sets of constraints either clash or are disjoint. Conditioning on a forced mark therefore increases the probability of having no earlier marks. Induction gives an upper bound $\prod_{a\in S}(1-s(1-s)^m)$ for avoiding marks on any anchor set $S$. Summing over directions bounds the Bernoulli probability of any cover by $p e^{-r}$. The monotone comparison to a fixed-size sample is applied once to this entire union.

For the converse, forcing an occupied site and its empty window gives an explicit coupling. A differential inequality for the probability generating function estimates the chance of zero marks from the expected number of changed marks. The two-direction calculation distinguishes incompatible anchors, disjoint constraints and shared empty sites. Counting dilations with large window intersections bounds the number of exceptional direction pairs. The one- and two-direction estimates then give a mean-square error at most $166/J^2$ for the fraction of physically covering directions about $e^{-r}$, where $J=\lfloor k^{1/8}\rfloor$, under the finite hypotheses in the proof.

Two Bernoulli densities $s=(1\pm1/J)/k$ bracket the density of a uniform $k$-subset. The estimated tail of the sample-size correction is at most $16/J^6$. At $m_c$, both intensities satisfy $r/\log k\to e^{-c}$. The union bound tends to zero when $e^{-c}>2$. When $8e^{-c}<1$, $J e^{-r}\to\infty$, and the mean-square estimate gives a positive fraction of successful directions with probability tending to one. The argument leaves the limiting behaviour for $-\log2\le c\le\log8$ undetermined.

## Source and verification

The [pinned Green 39 declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) permits every translate set of the given cardinality budget after the sample is drawn. The host comparison checks its exact type, square-root sample size, prime filter, budget and quantifiers.

[Huillet](https://arxiv.org/pdf/1106.2075) studies coverage by clockwise arcs from uniformly sampled sites in one fixed cyclic order. [Alon and Peres](https://doi.org/10.1007/BF01895704) study small maximal gaps produced by dilations of deterministic sets. The forced-mark argument uses the conditional-coupling method of Poisson approximation as developed by [Arratia, Goldstein and Gordon](https://doi.org/10.1214/aop/1176991491). Wittcop's [Long Gaps in Dilates of Random Sets](https://www.academia.edu/181370028/Long_Gaps_in_Dilates_of_Random_Sets_and_the_Minrank_of_Affine_Difference_Digraphs) studies dilations with a large empty gap. The quantity here minimizes the largest gap over directions of the same sample.

Lean 4.33.1 independently replayed the 10 modules affected in this qualification and audited 21 named axiom reports. The dependency-closed comparison qualified another 61 modules and 124 reports. A fresh comparison against the original declaration included 9 named reports and checked 282 upstream sources and 1,405 object components. Every reported axiom was among `propext`, `Classical.choice` and `Quot.sound`.

The duplicate check covered the live DeepMind issues and pull requests, Open Math Agents, the personal notebook and 27,609 Left to Solve records. Its only Green 39 entry concerns the one-percent variant. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [OMA variant](https://github.com/lefttosolve2/open-math-agents/pull/13768)

Finite enumeration checked 108,528 mark–cover equivalences, 2,784 conditional influence identities, 280,032 sample comparisons, 1,908 repulsive product bounds and 324 one-direction probability bounds.
