# Counts outside overlapping Hamming balls

Fix \(K\) linear coordinate systems \(b_i\) on \(\mathbb F_2^n\). Suppose each input coordinate occurs in at most \(D_n=o(\sqrt n)\) output rows across all systems. The same parity may occur in several systems. For every \(a>0\) and each integer radius satisfying \(2R_n+a\sqrt n\le n\), a positive fraction of the cube lies outside all \(K\) closed balls of radius \(R_n\). The bound holds uniformly over the centres. With two copies of the same system and opposite centres, the two closed balls of radius \(\lfloor n/2\rfloor\) cover the cube. [Window counts](overlapping-parity-windows/Green53OverlappingWindowLaws.lean)

Write \(A_n\) for the complement of those balls after deleting any \(o(2^n)\) points. For each fixed finite pattern size \(s\), there is \(\eta>0\) such that, in every sufficiently large dimension, at least \(\eta\,2^n\) translates of every labelled \(s\)-point pattern lie in \(A_n\). The pattern and centres may vary with the dimension. Taking the two shifts \(0,y\) gives \(A_n+A_n=\mathbb F_2^n\). [Uniform pattern counts](overlapping-parity-windows/Green53UniformPatternCentres.lean) · [Full sumset](overlapping-parity-windows/Green53SparseColumnDifferences.lean)

## The limiting covariance

An output row contributes its signed coefficient to the parity that it reads. If the Gram matrices of these coefficient vectors converge, the joint normalized readings converge to the centred multivariate Gaussian with that covariance, including singular covariance matrices. With varying covariances, take a convergent subsequence of the bounded matrices. Every centred Gaussian gives positive mass to each open neighbourhood of zero, which supplies the lower bound at a positive square-root margin. Repeating a basis for each pattern point multiplies its column incidence by at most the pattern size. Each erased point destroys at most \(s\) translates. [Gaussian limit](overlapping-parity-windows/Green53CorrelatedFrameGaussian.lean) · [Subsequence bound](overlapping-parity-windows/Green53CovarianceSubsequences.lean) · [Incidence and erasures](overlapping-parity-windows/Green53RepeatedFrameIncidence.lean)

Finite enumeration checked 3,904 covariance identities for pairs of bases in dimensions three and four, including all 168 changes of basis in dimension three. The same samples gave 103,424 two-point pattern and erasure comparisons. Jaber and Kumar study Hamming-ball coverings and the general finite-colouring question in Green's Problem 53. The estimates here use a bound on input incidence. [Jaber and Kumar](https://arxiv.org/abs/2606.07918) · [Green, Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in `NOTEBOOK`.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53SparseColumnDifferences
```
