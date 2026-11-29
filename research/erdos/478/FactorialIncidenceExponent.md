# A six-elevenths lower bound for distinct factorial residues

For every prime \(p\), write \(A_p=\{n!\bmod p:1\le n<p\}\). Then
\[
(p-2)^6\ \le\ 1331\,|A_p|^{11}.
\]
In particular \(|A_p|\ge 11^{-3/11}(p-2)^{6/11}\). For every real \(\beta<6/11\), the ratio \(|A_p|/p^\beta\) tends to infinity along the prime filter in Erdős 478. The exponent \(6/11\) exceeds \(8/15\) by \(2/165\). Hu proved the \(8/15\) bound using a Cartesian-product incidence theorem. The change here is to apply Lewko's later incidence bound to Hu's factorial transition lines. [Cleared inequality and explicit constant](Erdos478CanonicalIncidenceLowerBound.lean.in) · [Prime-filter divergence](Erdos478SuperSquareRootImage.lean.in) · [Hu](https://arxiv.org/abs/2608.01781) · [Lewko](https://arxiv.org/abs/2609.27023v3)

The same exponent holds throughout a prime field after arbitrary deletions. Take an interval \(I=[b,b+H)\) of integer indices with \(0\le b\) and \(b+H\le p\). Remove any finite set \(D\) of indices and put \(r=|D\cap I|\). Then
\[
\max(0,H-2-3r)^6
\ \le\ 1331\,\big|\{n!\bmod p:n\in I\setminus D\}\big|^{11}.
\]
For instance retaining all indices gives a bound in \(H\) at every start. Retaining any fixed fraction greater than \(2/3\) still gives the exponent \(6/11\) as \(H\) grows. The positive interval \(I=[1,p)\) uses only canonical indices. For the whole image one can also use the triple starting at zero, because \(0!=1!\). This supplies the extra start in the \(p-2\) bound. [Surviving triples and literal natural residues](Erdos478IncidenceAfterDeletions.lean.in)

## Counting transitions

Put \(T_a(x)=a+a^2/x\). Three consecutive factorials satisfy \(T_{(n+1)!}(n!)=(n+2)!\) whenever the indices are below \(p\). The ordered pair of the first two factorials determines \(n\), since their ratio is \(n+1\) in the field. A deleted index destroys at most three candidate starts. These facts turn the number of surviving triples into a lower bound on the number of successful transitions in their image. [Hu's finite transition identities](https://github.com/hxypqr/factorial-residues-mod-prime/blob/48bd9059408858b01097e3cf43774193d3151298/lean/MerelyTrue/FactorialResidues/FactorialTransitions.lean) · [Interval counts](Erdos478IncidenceAfterDeletions.lean.in)

For a nonzero residue set \(A\) of size \(a\), let \(t\le p\) be any lower bound for its number of successful transitions. Hu's Cauchy–Schwarz estimate and multiplicity calculation give
\[
t^2\le a(a^2+2I),
\]
where \(I\) is the number of incidences between \(A\times A\) and the distinct nonidentity graphs obtained from \(T_v\circ T_u^{-1}\) with \(u,v\in A\). There are at most \(a^2\) graphs. Mapping a graph to its slope and intercept preserves the incidence count exactly. Its graph in the plane is the affine line through \((0,c)\) in direction \((1,m)\), for slope \(m\) and intercept \(c\). [Hu's multiplicity theorem](https://github.com/hxypqr/factorial-residues-mod-prime/blob/48bd9059408858b01097e3cf43774193d3151298/lean/MerelyTrue/FactorialResidues/IncidenceAggregation.lean) · [Exact incidence count](Erdos478HuTransitionIncidences.lean.in) · [Affine-line identification](Erdos478LewkoGraphBound.lean.in)

Lewko's subcritical theorem bounds incidences between \(M\) points and \(N\) lines by \(3(MN)^{2/3}+M+N\) whenever \(MN\le p^3\). If \(a^4\le p^3\), it gives \(I\le3a^{8/3}+2a^2\), hence \(t^2\le6a^{11/3}+5a^3\le11a^{11/3}\) for \(a\ge1\). Cubing gives the factor \(11^3=1331\). If \(a^4>p^3\), the inequality \(t^6\le p^6<a^8\) suffices. The generic transition theorem assumes characteristic \(p\) and \(2\ne0\). The canonical and interval theorems cover \(p=2\) directly. [Lewko's proved subcritical theorem](https://github.com/mrklwk/szemeredi-trotter-lean/blob/844228bc6c042e59373888d1b69f4e215d1c00e4/MathCollab/IncidenceSubcritical.lean) · [Field estimate](Erdos478IncidenceTransitionPower.lean.in) · [Arithmetic](Erdos478TransitionPowerArithmetic.lean)

## Scope, attribution and replay

The pinned conjecture asks whether \(|A_p|/p\to1-e^{-1}\) along all primes. This lower bound remains sublinear. The proof identifies the natural-number remainders in the pinned image with Hu's field-valued image. Earlier work of Grebennikov, Sagdeev, Semchankau and Vasilevskii gave the square-root coefficient \(\sqrt2-o(1)\). Hu supplied the factorial identities, transition counting, and multiplicity-two estimate. Lewko supplied the incidence theorem. Historical priority for the consequence of combining these two inputs is unestablished. [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean) · [Grebennikov et al.](https://doi.org/10.4171/rmi/1422) · [Hu](https://arxiv.org/abs/2608.01781) · [Lewko](https://arxiv.org/abs/2609.27023v3)

Live checks on 29 November 2026 found the DeepMind statement work and Open Math Agents' conditional reduction and complement bridge. Left to Solve marked the host open. The earlier notebook contributions address factorial products, short-window images and residue deficits. The checked records yielded no matching unconditional six-elevenths bound. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/5229) · [Left to Solve](https://www.lefttosolve.com/p/Erdos478.erdos_478) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [Complement bridge](https://github.com/lefttosolve2/open-math-agents/pull/73610) · [Earlier notebook comparison](SignedInversionProducts.md)

The replay fetches the two authors' source archives at immutable revisions and verifies the complete source closure before and after three compatibility edits for Lean 4.33.1. All five Hu modules compile unchanged. Lewko's 21 modules require one explicit polynomial algebra import and two uses of the pinned multivariate-polynomial coefficient-addition lemma. The proof uses Hu's unconditional internal estimates and Lewko's proved incidence theorem. From the pinned Formal Conjectures checkout run the command below. Existing source archives can be passed with `--hu-archive PATH` and `--lewko-archive PATH`. [Replay command and source digests](replay-transition-incidences)

```sh
lake env python3 "$NOTEBOOK/research/erdos/478/replay-transition-incidences"
```

Independent enumeration checked Hu's incidence inequality on all 1,104 nonempty subsets of the nonzero elements of the fields of orders 3, 5, 7 and 11. All 41,589 interval and deletion patterns through prime 13 passed the surviving-triple and image inequalities. For \(p=101\) the canonical image has 64 elements.

The published replay checked 33 modules by exact name. All seven notebook modules and all 26 external modules reproduced byte-for-byte in the independent build. The pinned Erdős 478 source also passed separate kernel replay. Both builds checked 12 examples, including the literal host type, the small primes, and interval and deletion boundaries. The axiom audit of all 25 new public declarations and nine imported theorems found only subsets of `propext`, `Classical.choice` and `Quot.sound`. The host declaration separately reports its existing `sorryAx`.
