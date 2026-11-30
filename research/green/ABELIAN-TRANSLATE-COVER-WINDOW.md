# Small mixed sumsets for translate covers in finite abelian groups

Let \(A\) be uniform among the \(k=\lfloor\sqrt N\rfloor\)-element subsets of a finite abelian group \(G\) of order \(N\). Write \(M(A,k)\) for the least \(|T+U|\) over \(A+T=G\) and \(|U|\ge k\). For \(0<d<1/4\) and \(1<a<b\), all sufficiently large \(k\) satisfy
\[
 \Pr\!\left(\lfloor d k\log k\rfloor<M(A,k)\le\lfloor b k\log k\rfloor\right)
 \ \ge\ 1-\frac2k-4k^{1-a}.
\]
The threshold is uniform over finite abelian groups. The probability tends to one along any family whose orders tend to infinity. The upper witness consists of two fixed sets chosen before \(A\) is sampled. The lower bound allows both sets to depend on \(A\). The bounds leave the leading coefficient of the minimum open. [All-group window](Green39AbelianExpansionWindow.lean) · [Fixed critical-slice witnesses](Green39AbelianCriticalBlocks.lean) · [Uniform lower bound](UNIFORM-TRANSLATE-EXPANSION.md)

## A finite estimate at three independent sizes

Let \(a\) be the sample size, \(t\) the minimum test-set size, and \(L\) an integer budget, with \(0\le a,L\le N\) and \(1\le t\le N\). There are fixed \(T,U\subseteq G\) with
\[
 |U|\ge t,\qquad |T+U|\le L+4t,\qquad
 \Pr(A+T\ne G)\le (N/t)\exp(-aL/N).
\]
Consequently, for every \(1<c<b\) and all sufficiently large sample sizes \(a\le N\), there are fixed sets with \(|U|\ge\lceil N/a\rceil\), \(|T+U|\le\lfloor b(N/a)\log a\rfloor\), and failure probability at most \(a^{1-c}\). This includes growing samples away from the square-root scale. [Finite estimate](Green39FixedAbelianCover.lean) · [All sample scales](Green39AllSampleScales.lean)

### Construction

For \(t<N\), choose a subgroup \(H\) whose order \(h\le t\) is as large as possible. In \(G/H\) take any nonzero \(e\). The preimage of its cyclic subgroup has order \(h\,\mathrm{ord}(e)>t\). The segment \(P=\{0,e,\ldots,(\lceil t/h\rceil-1)e\}\) therefore has the prescribed length. Its full preimage \(U\) has at least \(t\) elements. [Quotient direction](Green39BlockDirection.lean) · [Fibre sizes](Green39ExpansionQuotients.lean)

Choose \(W\subseteq G/H\) of size \(\lceil L/h\rceil\) with at most one element of \(W+e\) outside \(W\). Such sets exist at every size. Starting from the empty set, add the unique outside image when it exists, or any new element when it does not. Each further translate of \(W\) can increase the union of consecutive translates by at most one. Hence \(|W+P-P+P|\le |W|+3(|P|-1)\). Lifting \(W\) to \(B\subseteq G\) and accounting for the two ceiling functions gives \(|B|\ge L\) and \(|B+(U-U)+U|\le L+4t\). The case \(t=N\) uses the whole group. [One-point boundary](Green39OneStepBoundaries.lean) · [Segment estimate](Green39LowBoundarySegments.lean) · [Lifted blocks](Green39UniformAbelianBlocks.lean)

A maximal disjoint family \(r+U\) has at most \(N/t\) representatives and satisfies \(G=R+(U-U)\). Set \(T=B+(U-U)\). If \(A+B\) contains \(R\), then \(A+T=G\). For each fixed \(r\in R\), missing \(r\) means avoiding the \(|B|\) elements of \(r-B\). The hypergeometric avoidance estimate and a union bound give the finite probability above. [Fixed-net calculation](Green39NetCoverProbability.lean)

## Scope and sources

Green 39 asks for a cover using at most \(100k\) centres with probability tending to one on prime cyclic groups. Its power-slice variant asks for a constant multiple of \(p^{1-\theta}\) centres. Here the construction bounds a mixed sumset and allows a logarithmic factor on the covering scale. Both original assertions remain open. The host comparison checks their exact declaration types and the equality between the source proportion and the uniform cyclic-slice event. [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

Bollobás, Janson and Riordan study the least number of covering translates, including random samples. Eliahou, Kervaire and Plagne determine the minimum sumset size of two sets of prescribed cardinalities in finite abelian groups. The constraint here is that one summand must cover a random third set by translation. Burntgogi formalized the separate \(1.01k\) variant. Searches of the DeepMind issue and PR tracker, Left to Solve and Open Math Agents found that variant. [Bollobás–Janson–Riordan](https://arxiv.org/abs/0910.3815) · [Eliahou–Kervaire–Plagne](https://researchportal.ip-paris.fr/fr/publications/optimally-small-sumsets-in-finite-abelian-groups/) · [Burntgogi](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595)

Independent Lean 4.33.1 verification covered 10 fresh kernels with 16 named axiom reports, 52 dependency-closed modules with 97 verified reports, and seven further reports from the direct host comparison. All reported axioms were standard. Exact checks covered 8,408 budget pairs on 39 group presentations. At orders at most 11 they checked 657,340 sample cases and 9,234 probability bounds, including the empty and full samples. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
