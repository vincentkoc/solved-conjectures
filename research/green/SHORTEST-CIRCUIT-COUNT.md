# Counting shortest odd circuits in a binary sumset complement

Let \(A\subseteq\mathbb F_2^n\), put \(D=(A+A)^c\), and suppose the signed notebook density threshold \(h_{2s}<|A|/2^n\) holds. Put \(g=2s+3\) and \(\Delta=(3n+6-5g)_+\). Either \(A+A\) contains the kernel of a linear map to \(\mathbb F_2^2\), or \(D\) contains at least
\[
  2^{\left\lfloor (g-1105\Delta-7656)_+/3\right\rfloor}
\]
distinct shortest odd zero-sum subsets. In particular, if \(\Delta/n\to0\), then for every fixed \(0\le b<1/5\) the two-coordinate kernel or the lower bound \(2^{\lfloor bn\rfloor}\) holds for all sufficiently large \(n\). This gives a sufficient condition for a codimension-at-most-two subspace when the number of shortest odd circuits grows subexponentially. The conclusion counts subsets of the actual forbidden directions. [Finite and asymptotic sumset theorems](shortest-circuit-count/Green51SumsetCircuitAbundance.lean)

The counting argument applies to arbitrary binary vector sets of odd girth at least \(g>0\) that meet the kernel of every two-coordinate linear map. Choose a shortest odd circuit \(C\) and complete \(C\setminus\{p\}\) to a basis of the span of \(D\) using labels from \(D\). Write \(Z\) for the extra labels. Each selected direction \(u\) has an expression as the sum of a set \(S_u\subset C\) and a set \(A_u\subset Z\). The preceding circuit structure theorem supplies a set \(K\) of exceptional sites and disjoint triples \(T_u=S_u\setminus K\). Keep the rows having two private labels and choose a pair \(L_u\) in each. Let \(Y\) index the retained rows and \(H=\bigcup_{u\in Y}L_u\). [Circuit structure](CIRCUIT-ROW-STABILITY.md) · [Private pairs](shortest-circuit-count/Green51DisjointCoordinatePairs.lean)

For a subset of rows, take the symmetric differences of \(S_u\cap K\) and of \(A_u\setminus H\). At least \(2^{(|Y|-|K|-|Z\setminus H|)_+}\) subsets have both differences empty. For each such subset, exchange the three circuit positions \(T_u\) for \(u\) and its two private labels. The selected rows have distinct markers \(u\) outside \(C\cup Z\), as seen from the dual basis. The new set has the same size and vector sum as \(C\), so it too is a shortest odd circuit. Reading its markers recovers exactly which rows were exchanged. The finite loss follows by substituting the bounds for \(K\), the retained rows and the unused labels. [Cancellation count](shortest-circuit-count/Green51CancelledRowMasks.lean) · [Distinct circuit trades](shortest-circuit-count/Green51CircuitTradeFamilies.lean) · [Finite exponent](shortest-circuit-count/Green51ShortestCircuitCount.lean)

Geelen and Nelson bound the critical number of dense binary matroids subject to restrictions on circuits of a fixed odd length. The hypothesis here places the shortest odd length near three fifths of the rank, and the conclusion counts circuits of that minimum length. The density-to-girth input for \(D=(A+A)^c\) uses the folded-cube argument from the preceding notebook and the work of Kohlmeyer and Kruer on Green 51. [Geelen and Nelson, Theorems 1.1 and 3.1](https://www.math.uwaterloo.ca/~apnelson/oddcycles.pdf) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

An independent finite calculation tested 1,211 binary presentations, 2,867 exchanges with zero combined error and 157,440 subsets in direct enumerations. In the 13 presentations with zero error on every row, choosing any subset of the rows gives a shortest circuit. These examples test the counting mechanism without imposing the two-coordinate obstruction.

Independent qualification checked 83 notebook source hashes and 86 kernel objects. There were 75 prior dependency-closed receipts and 11 fresh checks, including both pinned host modules and the literal comparison. The 8 new modules matched independently compiled objects byte for byte. All 16 new declarations and 295 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SumsetCircuitAbundance
~~~
