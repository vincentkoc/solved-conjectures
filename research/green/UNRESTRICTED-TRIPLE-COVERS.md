# Triple-set growth of unrestricted translate covers

Let \(G\) be a finite abelian group of order \(N\). Choose \(A\) uniformly among the \(k=\lfloor\sqrt N\rfloor\)-subsets of \(G\). Minimize \(|T+T-T|\) over **all** sets \(T\) with \(A+T=G\). For cyclic groups the minimum has order \(k\log k\) with high probability. More precisely, for every \(0<d<1/4\) and \(b>1\), it lies in
\[
  \bigl(\lfloor d k\log k\rfloor,\;3\lceil b k\log k\rceil\bigr]
\]
with probability tending to one. For every \(1<a<b\), the failure probability is at most \(1/k+k^{1-a}\) at all sufficiently large cyclic orders. The lower bound holds uniformly over all finite abelian groups of sufficiently large order with failure at most \(1/k\). The upper bound uses the single interval \(\{0,\dots,\lceil b k\log k\rceil-1\}\) for its centre set. The minimum is defined as zero on infeasible samples. For \(k>0\) the full group supplies a feasible centre set. [Minimum and limit](Green39MinimumTripleCover.lean) · [Uniform lower rate](Green39UnrestrictedTripleGrowth.lean) · [Interval upper rate](Green39CyclicTripleUpper.lean)

## Consequence for the original question

On the same lower-bound event every cover with \(|T|\le Ck\), \(C>0\), satisfies
\[
  \frac{|T+T|}{|T|} > \left(\frac{d\log k}{C}\right)^{1/3}.
\]
Indeed \(|T+T-T|\,|T|^2\le |T+T|^3\) by the Plünnecke–Ruzsa inequality. Take \(C=100\) in the pinned Green 39 declaration. Requiring both the displayed doubling bound and \(|T+T-T|>dk\log k\) changes its unrestricted probability by at most \(1/k\) for large \(k\). The two limit-one assertions are equivalent on the exact prime filter. This proves a necessary condition for every small witness. Whether such witnesses exist with probability tending to one, and the sharp constant for the minimum triple-set size, remain open. [Source comparison and equivalence](Green39CanonicalTripleWitness.lean) · [Doubling inequality](Green39UnrestrictedDoubling.lean) · [Petridis, Plünnecke-type estimates](https://arxiv.org/abs/1101.3507) · [Pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean)

## Finite lower bound

Suppose \(1\le s\le k\), \(k^2\le N\), \(m\le hs\) and \(k+m<N\). Put \(\mu=N\exp(-km/(N-k-m))\). For positive \(k,m\) the probability of any cover with \(|T+T-T|\le m\) is at most
\[
 (h+1)(s+1)N^{h+s}\exp\!\left(-\frac{\mu^2}{2km^2}\right).
\]
Every feasible \(T\) has \(|T|\ge N/k\ge k\). Select an \(s\)-subset \(U\) of \(T\). Since \(|T+U|\le m\), Ruzsa's covering lemma provides \(X\subset T\) of size at most \(h\) such that \(T\subset B=X+(U-U)\subset T+T-T\). Each pair \(X,U\) thus specifies a candidate \(B\) of size at most \(m\) that also covers. [Finite probability bound](Green39UnrestrictedCoverBound.lean) · [Ruzsa compression](Green39TripleContainers.lean) · [Catalogue size](Green39TripleCatalogue.lean)

For fixed \(B\), the expected number of uncovered elements is at least \(\mu\). Exchanging one sampled element changes that count by at most \(m\). Applying the finite-slice concentration theorem formalized by Burntgogi and summing over candidates gives the finite bound. With \(m=\lfloor dk\log k\rfloor\), choose \(s=\lceil\sqrt k\rceil\) and \(h=\lceil\sqrt k\log k\rceil\). The catalogue logarithm is \(O(\sqrt k\log^2 k)\). The negative exponential in the tail dominates it when \(1-2d>1/2\). [Fixed-template mean](Green39FixedTemplateMeans.lean) · [Exchange bound](Green39FixedTemplateTails.lean) · [Burntgogi's original contribution](https://github.com/lefttosolve2/open-math-agents/pull/13768)

## Cyclic upper bound

A failed interval cover yields an occupied site followed by \(m\) empty sites. For \(2\le N\), \(1\le k\le N\), \(m<N\), the exact union bound for this event is
\[
 N\binom{N-1-m}{k-1}\big/\binom Nk
 \;\le\; k\exp\!\left(-\frac{m(k-1)}{N-1}\right).
\]
Erasing the specified occupied site injects its bad samples into the \((k-1)\)-subsets of the complement of that site and the following \(m\) sites. The interval has triple-set size at most \(3m\). Counting occupied starting sites gives the leading upper coefficient \(3\) under the fixed-cardinality law. [Cyclic gap witness](Green39CyclicGaps.lean) · [Injection](Green39AnchoredGapCounts.lean) · [Tail bound](Green39CyclicGapTail.lean)

## Sources and checks

Bollobás, Janson and Riordan study the number of translates in group coverings. The random-circle spacing literature treats related gap questions. The contribution here concerns the triple-set size across every admissible centre set on the critical uniform slice. The finite concentration input is credited in the imported proof. Searches covered the DeepMind issue and PR tracker, Left to Solve's solved inventory, Open Math Agents, and the personal notebook. [Bollobás–Janson–Riordan](https://www2.math.uu.se/~svantejs/papers/sj240.pdf) · [Random coverage of the circle](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-the-random-coverage-of-the-circle/E38B9A1E8EE6F095E0438710F41DA7B6) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [Earlier affine-family result](https://github.com/vincentkoc/solved-conjectures/pull/910)

Independent Lean 4.33.1 kernel replay verified 15 new modules with 28 named axiom reports. It reused 28 previously certified dependency modules and 55 reports after checking recursive imports, source and object hashes, compiler and upstream pins. After a whitespace correction, replay rechecked all 12 affected modules (24 reports), validated the other 31 dependency receipts (59 reports), and repeated the seven direct reports comparing against the pinned declaration. All reported axioms were standard. Exact enumeration checked 1,324 critical-sample minima at cyclic orders 2 through 14 and 1,014 anchored gap bounds over 32,751 nonempty samples. Codex assisted with formalization and verification. [Replay instructions](../README.md#replay)
