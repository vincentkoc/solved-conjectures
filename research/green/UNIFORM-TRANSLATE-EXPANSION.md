# Expansion of every translate-cover witness

Let \(A\) be a uniformly chosen \(k=\lfloor\sqrt N\rfloor\)-subset of a finite abelian group \(G\) of order \(N\). Fix \(0<d<1/4\). For every sufficiently large \(k\), with failure probability at most \(2/k\), **every** \(T\) with \(A+T=G\) satisfies
\[
  |T+S|>d k\log k\qquad\text{for every }S\subseteq G\text{ with }|S|\ge k.
\]
Both \(T\) and \(S\) may depend on \(A\). The threshold for \(k\) is uniform over the groups. [Uniform rate](Green39UnrestrictedSumsetGrowth.lean)

Every cover has \(|T|\ge N/k\ge k\). Taking \(S=T\) and \(S=-T\) shows that for a witness of size at most \(Ck\), \(C>0\), both \(|T+T|/|T|\) and \(|T-T|/|T|\) exceed \(d\log k/C\). In Green 39, \(C=100\). Imposing uniform expansion on the original existential changes its probability by at most \(2/k\) eventually and preserves its prime-filter limit-one assertion. This leaves the existence probability of witnesses of size \(100k\) or less open. [Signed growth and source equivalence](Green39ExpandingSourceWitness.lean) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

For a cyclic group of order \(N\), minimize \(|T+S|\) over the same covers \(T\) and all \(|S|\ge k\). For every \(1<a<b\), that minimum falls in
\[
  \bigl(\lfloor d k\log k\rfloor,\;\lceil b k\log k\rceil+k\bigr]
\]
with failure at most \(2/k+k^{1-a}\) for all sufficiently large \(k\). The upper bound uses a covering interval \(T\) and a second interval \(S\) of size \(k\). The best leading coefficient remains open. [Cyclic minimum and limit](Green39MinimumMixedCover.lean) · [Covering interval](Green39CyclicTripleUpper.lean)

## Why two short selections suffice

Write \(L\) for the maximum number of **ordered off-diagonal** representations of any one element by \(A+A\). For a fixed sum \(y\), distinct unordered off-diagonal pairs are disjoint in every abelian group, including groups with elements of order two. If \(L>2j\), some \(j\) such pairs lie in \(A\). Orient the pairs by a fixed ordering of \(G\). There are at most \(\binom Nj\) choices of their first endpoints for each \(y\), and a prescribed \(2j\)-point pattern lies in \(A\) with probability at most \((k/N)^{2j}\). For \(2j\le k\) and \(k^2\le N\), this gives \(\Pr(L>2j)\le N/j!\). In particular \(L\le 2(1+\lceil 8\log k\rceil)\) with failure at most \(1/k\) eventually. [Disjoint patterns](Green39DisjointSumPatterns.lean) · [Inclusion probability](Green39FixedPatternInclusion.lean) · [Factorial tail](Green39MaximumOffDiagonalSums.lean) · [Logarithmic threshold](Green39TypicalPairMaximum.lean)

Suppose \(A+T=G\), \(|S|\ge k\), and \(|T+S|\le m\). For each \(x\), choose a map \(f_x:S\to T\) with \(x-u-f_x(u)\in A\) for each \(u\in S\). A fibre \(R=f_x^{-1}(v)\) lies in both \(S\) and a reflected translate of \(A\). Hence \(|R|(|R|-1)\le L|S+S|\). Plünnecke's inequality with base \(T\) gives \(|S+S|\,|T|\le |T+S|^2\). An integer \(M\) with \(L m^2 < M^2 k\) bounds every fibre. [Fibre estimate](Green39SparseSumFibres.lean) · [Plünnecke estimate and compression](Green39SumsetCompression.lean) · [Petridis](https://arxiv.org/abs/1101.3507)

Choose \(r\le k\) with \(2Mr\le k\). For any \(r\)-subset \(E\) of \(T\), at most \(Mr\) points of \(S\) have \(f_x(u)\in E\). Counting short lists from \(S\) gives one subset \(U\) for which every \(f_x(U)\) has more than \(r\) elements. A second list from \(T\) gives a set \(V\) meeting all these images. Thus \(A+(U+V)=G\) and \(|U+V|\le m\). At \(m=\lfloor d k\log k\rfloor\), each list has length \(O(\sqrt{k}\log^4 k)\). This two-list description works even when the original \(S\) and \(T\) are unrelated. [Two selections](Green39TwoShortSelections.lean) · [Integer budgets](Green39DoubleSelectionBudgets.lean)

Apply the fixed-template lower-tail bound to each possible \(U+V\). The logarithm of the number of candidates is \(O(\sqrt{k}\log^5 k)\), while the fixed-template negative exponent dominates that quantity for \(d<1/4\). The resulting probability is at most \(1/k\) on the event of bounded off-diagonal multiplicities. Adding its exceptional probability gives \(2/k\). [Finite certificate](Green39SmallSumsetCoverTail.lean) · [Entropy estimate](Green39DoubleCatalogueCosts.lean) · [Fixed-template proof](https://github.com/vincentkoc/solved-conjectures/pull/914)

## Attribution and verification

Bollobás, Janson and Riordan study the translate count and covering efficiency. Burntgogi formalized the separate one-percent theorem for Green 39 and its finite-slice concentration input, used here through the fixed-template estimate. The present result concerns expansion against arbitrary test sets and strictly strengthens the earlier cube-root logarithmic bound on positive doubling. Live searches covered the DeepMind issue and PR tracker, the Left to Solve solved inventory, Open Math Agents and the personal notebook. [Bollobás–Janson–Riordan](https://www2.math.uu.se/~svantejs/papers/sj240.pdf) · [Burntgogi's proof](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595)

Independent replay used Lean 4.33.1. 15 new modules produced 29 named axiom reports. 42 dependency-closed modules supplied 80 verified reports, and seven additional reports accompanied direct comparison with the pinned declaration. All reported axioms were standard. Exact calculations covered 5,330 critical samples across 20 finite groups, with 1,164,576 cross-sum inequalities and 1,324 cyclic interval certificates. A second enumeration without symmetry reduction agreed on all 147 samples at the smallest tested orders. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
