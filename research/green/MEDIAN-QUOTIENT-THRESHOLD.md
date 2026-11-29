# Exact affine codimension for every fixed number of bases

Fix \(K\ge1\). In each of \(K\) independently and uniformly chosen ordered bases of \(\mathbb F_2^n\), remove one closed Hamming ball of radius \(\lfloor n/2\rfloor\). Call the remaining set \(A\), after any further deletion of \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). Define \(d_K\) as the least nonnegative integer \(d\) such that
\[
  (2^d)^K < 2^d(2^d-1)^K .
\]
With probability tending to one as \(n\to\infty\), the largest affine dimension in \(A+A\) is **\(n-d_K\)** in even dimension and **\(n-1\)** in odd dimension. The same basis tuple works for all centres and all allowed deletions. [Main theorem](median-quotient-threshold/Green53ExactMedianCodimension.lean) · [Integer test](median-quotient-threshold/Green53HalfSpaceThreshold.lean)

| \(K\) | \(1\)–\(4\) | \(5\)–\(15\) | \(16\)–\(42\) |
| --- | --- | --- | --- |
| \(d_K\) | 2 | 3 | 4 |

## The two estimates

Put \(M=2^d\) and \(\lambda=M(1-1/M)^K\). Below one, the first-moment blocking bound rules out an affine flat of codimension \(d\) in even dimension. Above one, a second-moment argument finds such a flat. Equality cannot occur at \(d\ge1,\ K\ge2\), by parity of the two sides after cancelling \(M\). The single-basis boundary follows from its exact Hamming geometry. [Blocking estimate](MEDIAN-AFFINE-BLOCKING.md) · [Arithmetic boundary](median-quotient-threshold/Green53FiniteThresholdBands.lean)

To build a flat, prescribe a nonzero value \(a\) in a quotient. Ask that the projected columns of each basis all avoid \(a\) and sum to zero. The antipode then projects to zero and each of its distance-one neighbours projects to its column value. The entire fibre at \(a\) avoids every missing difference. For fixed \(M\ge4\), completing the last two columns with a prescribed sum costs at most a constant factor in the count of admissible words. [Physical flat](median-quotient-threshold/Green53QuotientStarAvoidance.lean) · [Two-column completion](median-quotient-threshold/Green53AdmissibleSyndromeWords.lean)

Write the ambient space as \(W\times U\), with \(|W|=M\), and test the maps \((x,u)\mapsto x+f(u)\) for all linear \(f:U\to W\). For two maps \(f,g\), let \(H=\operatorname{im}(g-f)\), \(h=|H|\). If \(H=W\), their column tests are independent, including the sum constraint. In general, one independent column avoids the specified value in both maps with probability \(1-2/M+1/(Mh)\). At most \(h^{\dim U}\) choices of \(g\) have this range for fixed \(f,H\). Every proper range therefore contributes a geometric term with ratio
\[
 \frac{h}{M}\left(1+\frac{M/h-1}{(M-1)^2}\right)^K<1.
\]
Conditioning the column arrays on all \(K\) bases being invertible costs a factor of at most \(4^K\). [Range count](median-quotient-threshold/Green53SubspaceChannelCounts.lean) · [Second moment](median-quotient-threshold/Green53QuotientRarePairs.lean) · [Transfer to bases](median-quotient-threshold/Green53FrameTrialTransfer.lean)

Bishnoi, D’haeseleer, Gijswijt and Potukuchi study random affine blocking sets. Cohen and Lempel study intersecting binary codes, and Kumar, Li, Mosheiff and Shavit give a general threshold theory for local properties of random linear codes. Here the block sum, invertibility of each chart and the earlier exact missing-difference description link the calculation to the original Hamming sumset. [Blocking sets](https://arxiv.org/html/2301.09457) · [Intersecting codes](https://doi.org/10.1016/0012-365X(85)90190-6) · [General threshold theory](https://arxiv.org/abs/2611.07661) · [Green’s problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

Finite checks covered 78 zero-sum word counts and 349 two-map counts and subspace-rate inequalities. The theorem concerns this family of sets. Green’s unrestricted problems 51 and 53 remain open.

The qualification covered 96 notebook modules. It reused 73 dependency-closed kernel receipts and freshly replayed the remaining 26 modules, including both pinned problems and the canonical type comparison. All 337 distinct axiom reports used only the standard axioms. The 23 new modules contain 99 checked declarations.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53ExactMedianCodimension
~~~
