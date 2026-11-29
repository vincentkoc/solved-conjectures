# Bounded menus of cyclic progression directions

Fix \(r\) unit steps \(d_i\) in \(\mathbb Z/N\mathbb Z\). For each step partition the same \(k\)-element input \(A\) independently. A pair \(X,Y\) in partition \(i\) qualifies if there is a translated progression \(I=a+[0,L)d_i\), with \(2\le L\le N\), such that
\[
3000|X||Y|\le3001L,\qquad 2999L\le3000|(X+Y)\cap I|.
\]
Let \(H\) count the union of the full sumsets of all qualifying pairs across all directions, including spill outside each progression. Put \(D_r=\max(3,(r+1)^{6257r})\). Then
\[
2D_r H\le(D_r-1)k^2.
\]
For \(k^2\le2N+B\) and \(N-H\le h\), this gives \(k^2\le D_r(B+2h)\). In linear budgets \(B\le bk,\ h\le ck\), one obtains \(k\le D_r(b+2c)\). [Finite bound for actual unit steps](Green33UnitDirectionBudget.lean) · [Linear budget and limiting number of directions](Green33EscapingDirectionCounts.lean)

At Green's target size \(k/\sqrt N\to\sqrt2\), every fixed menu size \(r\) leaves uncovered a fraction at least \(1/D_r-o(1)\). The unit steps, all parts, translations and progression lengths may change at every modulus. If the union covers a fraction tending to one, its menu sizes tend to infinity. Repeating a step allows an additional independent partition, and counts as another menu entry. The theorem **green_iff_direction_menus** uses the ordinary full-sumset condition and adds the upper density estimate simultaneously for all menu sizes and choices. The unrestricted Green conjecture remains open. [Pinned-witness equivalence](Green33CriticalDirectionMenus.lean) · [Green 33](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean)

## The common graph

Make one graph on \(A\) per menu entry, joining elements whose parts form an eligible pair. Multiplication by \(d_i^{-1}\) converts its progressions to ordinary intervals. It also transports the parts, the full pair sumsets, and intersections with the test interval. For \(k^2\le3N\) the preceding one-direction theorem bounds each graph's clique number by 6257. Every covered residue is the sum attached to an edge of the union graph. [Change of coordinates](Green33CyclicProgressionCoordinates.lean) · [Graph on the original input](Green33ProgressionCharts.lean) · [One-direction clique bound](UNIFORM-INTERVAL-DENSITY-GAP.md)

For the finite Ramsey estimate, suppose the clique bounds of the \(r\) graphs on a set \(S\) are \(c_i\), and every pair in \(S\) is an edge of at least one graph. Then \(|S|\le(r+1)^{\sum_i c_i}\). Choose a vertex \(p\). Its \(r\) neighborhoods cover \(S\setminus\{p\}\). In neighborhood \(i\), any clique of color \(i\) extends by adjoining \(p\). Thus its budget drops by one while the other budgets are still valid. Induction on the total budget proves the estimate, allowing the neighborhoods to overlap. Mathlib's Turán inequality then bounds the union edge count. When \(k^2>3N\), \(H\le N\) already suffices. The explicit constant is deliberately coarse. The preceding theorem gives the larger one-direction gap \(1/6257\). [Finite Ramsey argument](Green33FiniteCliqueMenu.lean) · [Turán application](Green33BoundedDirectionMenus.lean) · [Mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.html)

## Scope and verification

The earlier exact-progression theorem permits arbitrary overlapping summands and requires the entire progression with injective addition. Here each chart has an actual partition, and eligible pairs may have missing outputs and collisions at the stated tolerance. The current OMA reduction formulates the original size condition as an integer near-equality. [Exact progression rectangles](OVERLAPPING-PROGRESSION-RECTANGLES.md) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116452) · [Left to Solve](https://lefttosolve.com/api/problems/Green33.green_33)

Coordinate checks compared direct cyclic progression counts with the inverse-unit images for 3,848 charts in 1,540 menus. In 92 menus the union explained strictly more residues than any one chart. Lean 4.33.1 freshly compiled and kernel-replayed the seven new modules (13 named axiom reports). Fifteen dependency-closed replay receipts (44 reports) matched the compiler, sources, objects and imports. Five additional axiom reports accompany the comparison with the pinned host. Every report used only standard Lean axioms. Codex assisted with formalization and testing. [Replay](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
