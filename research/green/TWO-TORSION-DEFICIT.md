# Two-torsion and the covering deficit

Let \(A+A=G\) in a finite abelian group, with repetitions allowed. Write \(k=|A|\) and \(T=|\{x\in G:2x=0\}|\). If \(k^2\le 2|G|+H\), a single absolute \(C\) gives \(2T\le C(H+1)^2\) for every group, budget and size. Beyond \(k\ge\max(R,4H+1)\), for a uniform \(R\), the sharper inequality is \(2T\le H^2+3H+4\). In particular any sequence with fixed additive deficit has bounded binary quotient rank. [Ordinary bases](Green33AbelianTorsionObstruction.lean) · [Binary quotient rank](Green33TorsionBudgetApplications.lean)

## Counting reflected pairs

Suppose \(c-A=A\), and let \(m=|\{a\in A:2a=c\}|\). Two finite counts give
\[
 2|G|+m\le k^2+2,\qquad 2|G|+2T+2m\le k^2+m^2+4.
\]
There are \(T\) sums \(s\) with \(2s=2c\). On every such noncentral fibre, interchanging a pair and reflecting both entries preserve its sum. The orbit has size four unless a diagonal or a pair of reflection-fixed points intervenes. Counting those exceptions separately, then using the exact count of \(k\) ordered pairs over \(c\), gives the second inequality. The first gives \(m\le H+2\). The notebook's uniform reflection theorem supplies the center when the size exceeds the stated threshold. The elementary basis order bound handles smaller sizes. [Pair orbits](Green33TorsionReflectionFibers.lean) · [Summed inequalities](Green33TorsionDeficitCount.lean) · [Uniform reflection](Green33AbelianBoundedDefect.lean)

## Lee coverings

For any list of \(n\) generators, take the set consisting of zero and their two signs. If its self-sum is \(G\), then
\[
 |G|+T\le 2n^2+2n+2 .
\]
The generating set is centrally symmetric. Generators of order at most two cost a single label, giving \(k+m\le2n+2\) including repetitions and zero generators. Thus a finite-index lattice \(L\subseteq\mathbb Z^n\) that covers at Lee radius two and has \(2n^2+2n+1\le[\mathbb Z^n:L]+t\) satisfies \(|(\mathbb Z^n/L)[2]|\le t+1\). These are all-dimension bounds. [Signed generators](Green33LeeTwoTorsion.lean) · [Lattice quotient](Green33LatticeTorsionSurplus.lean)

If \(r\) independent binary parity checks vanish on \(L\), then \(2^r\le t+1\). The combined checks induce a surjection to \(\mathbb F_2^r\). Every exponent-two quotient factors through \(G/2G\), whose order equals \(T\) by the doubling homomorphism. For one nonzero check, let \(h\) count the coordinate generators on which it takes value one. The odd half of \(G\) must be covered by opposite-parity pairs. With \(s=n-2h\), this gives \(2s^2+2s+1\le t\). [Binary quotients](Green33BinaryQuotientSurplus.lean) · [Opposite-parity pairs](Green33BinaryFiberBudget.lean) · [Weight of one check](Green33LeeParityWeights.lean)

## Scope and provenance

Green 33 asks whether cyclic ordinary bases approach the counting bound in relative error. Its canonical predicate allows equal summands. The torsion theorem applies to all finite abelian groups under the displayed additive-deficit hypothesis. In cyclic groups the two-torsion has order at most two. Leung and Zhou treat perfect radius-two lattice coverings and the corresponding even-degree Moore-bound case. He and Zhou study the defect-one case for abelian Cayley graphs of diameter two. The inequalities above retain the full two-torsion at arbitrary covering surplus. [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613) · [Leung and Zhou](https://arxiv.org/abs/1808.08520) · [He and Zhou](https://doi.org/10.1007/s10801-023-01241-7)

A finite check evaluated 48,556 reflected basis/center pairs and 3,439 Lee covering lists in small cyclic and product groups. Six lists attained equality in the Lee bound. The clean Lean 4.33.1 replay rooted at **Green33TorsionBudgetApplications** checks 77 notebook modules. The nine new sources print axioms for 14 declarations. Codex assisted with the formalization. [Replay instructions](../README.md#replay)
