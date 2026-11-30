# Missing directions in quotients

Fix \(j\ge1\) and \(0<c<1/\sqrt\pi\). There is an integer \(L>0\) such that, for all sufficiently large \(n\), any \(A\subseteq\mathbb F_2^n\) of density at least \(1/2-c/\sqrt n\) satisfies one of two conclusions. Its double contains a linear subspace of codimension at most \(j\), or the missing directions \(D=(A+A)^c\) occupy at least \(n^j/L\) distinct cosets of **every** subspace \(W\) with \(L\dim W\le n\). In particular, finding \(o(n^j)\) occupied cosets after quotienting by \(o(n)\) dimensions suffices for the first conclusion. Both the subspace and the quotient may vary with the input. [Density and quotient theorems](quotient-direction-mass/Green51RobustProjectedDirections.lean)

For any finite set \(D\), write \(H_j(D)\) for the rank of its squarefree monomial evaluation matrix through degree \(j\). If \(\pi_W\) denotes the quotient map, the finite estimate is
\[
H_{k+1}(D)\ \le\ |\pi_W(D)| + \dim W\sum_{i=0}^k\binom ni .
\]
Translation differences of degree-\((k+1)\) evaluation columns are linear images of the degree-\(k\) columns. Choose a basis of \(W\). Telescoping a translation along basis vectors places all differences within quotient fibres in the sum of these lower-degree image spaces. One representative per occupied fibre accounts for the remaining rank. Combining the estimate with the forbidden-direction rank lower bound gives the stated alternative. [Difference identity](quotient-direction-mass/Green51MultilinearColumnDifferences.lean) · [Rank estimate](quotient-direction-mass/Green51QuotientEvaluationRank.lean) · [Lower bound](POLYNOMIAL-KERNEL-WITNESSES.md)

A separate binary-elimination computation checked the finite inequality for 31,768 sets, degrees and subspaces in dimensions one through four. In 27,866 cases the evaluation rank exceeded the number of occupied cosets.

Independent qualification checked 76 notebook source hashes and 79 kernel objects. There were 71 prior dependency-closed receipts and 8 fresh checks, including both pinned host modules and the literal comparison. The 5 new modules matched independently compiled objects byte for byte. All 9 new declarations and 273 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RobustProjectedDirections
~~~
