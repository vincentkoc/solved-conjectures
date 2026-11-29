# Hamming balls with a subcritical incidence budget

Fix \(K\) invertible binary \(n\times n\) matrices, and let \(I_n\) be the total number of ones in them. Suppose \(I_n=o(n^{3/2})\). For each \(a>0\), take a closed Hamming ball in each coordinate system with arbitrary centre and common integer radius satisfying \(2R_n+a\sqrt n\le n\). After deleting any further \(o(2^n)\) points from the complement, the surviving set \(A_n\) has \(A_n+A_n=\mathbb F_2^n\) in every sufficiently large dimension. [Sumset theorem](exceptional-column-windows/Green53AverageColumnDifferences.lean)

More generally, for every fixed pattern size \(s\), at least \(\eta 2^n\) translates of every labelled \(s\)-point pattern lie in \(A_n\), for some \(\eta>0\) and all sufficiently large \(n\). The centres, deleted points and pattern may vary with \(n\). The same conclusions hold when a common set of \(o(n)\) input coordinates has arbitrary incidence and every remaining coordinate occurs in \(o(\sqrt n)\) rows uniformly. This includes matrices with a column of weight \(n\). [Pattern theorem](exceptional-column-windows/Green53IncidencePatternTransfer.lean) · [Total incidence criterion](exceptional-column-windows/Green53SubcriticalIncidenceBudget.lean)

## Conditioning on the exceptional coordinates

Fix the exceptional bits. In each basis, clipping the exceptional columns may leave zero or repeated row parities. One can retain distinct nonzero clipped rows and lose at most as many rows as there are exceptional columns. The signs of surviving rows may depend on the fixed bits. The correlated Gaussian estimate applies uniformly on these slices. Over the entire cube the discarded rows of each basis are orthogonal before clipping, so the mean square of their signed sum equals their number. This controls the fraction of points lost in passing from the retained scores to the original Hamming distances. [Row selection](exceptional-column-windows/Green53RestrictedRowCardinality.lean) · [Slice counts](exceptional-column-windows/Green53LowIncidenceSlices.lean) · [Discarded scores](exceptional-column-windows/Green53VanishingRowLoss.lean)

Repeating each coordinate system at the translated pattern centres multiplies its incidence by at most \(s\), and each deleted point destroys at most \(s\) translates. Finite enumeration checked 2,368 row selections across 232 bases and 27,136 variance and averaging identities. The square-root margin and the incidence hypotheses delimit this result. Green's general finite-colouring question remains open. [Prior correlated-window theorem](OVERLAPPING-PARITY-WINDOWS.md) · [Jaber and Kumar](https://arxiv.org/abs/2606.07918) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53AverageColumnDifferences
```
