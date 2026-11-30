# Typical affine flats in odd-dimensional graph sumsets

Let \(n=2m+1\) and choose a function \(f:\mathbb F_2^{m+1}\to\mathbb F_2^m\) uniformly. Its graph \(A\), transported into \(\mathbb F_2^n\) by any fixed linear isomorphism, has exactly \(2^{m+1}\) elements. Write \(D(A+A)\) for the greatest dimension of an affine subspace contained in its double. The same random graph satisfies
\[
  \left(\frac{|A+A|}{2^n},\frac{D(A+A)}{\lfloor\log_2 n\rfloor}\right)
       \ \longrightarrow\ (1-e^{-1},1)
       \quad\text{in probability.}
\]
The chart can vary with \(m\). At \(L=\lfloor\log_2 n\rfloor\) and \(J=\lfloor\log_2(L+1)\rfloor\), the dimension belongs to \([L-2,L+J+14]\) with probability tending to one. For \(n\ge2^{40}\) the probability of exceeding the upper bound is at most \(2^{-m}\). [Joint limit](rectangular-graph-flats/Green51RectangularGraphFlats.lean) · [Finite tail](rectangular-graph-flats/Green51RectangularFlatTails.lean)

For every sufficiently large \(n\), there exists a set of size \(2^{\lceil n/2\rceil}\) having double density at least \(1/2\) and largest affine dimension at most \(L+J+14\) **if and only if \(n\) is odd**. In odd dimension the construction works at every fixed density below \(1-e^{-1}\). In even dimension, at most one sum comes from equal inputs and the remaining sums come from unordered pairs of different inputs. Their total falls short of half the ambient group. The previous graph result gives joint convergence in even dimension with density \(1-e^{-1/2}\), and the directional mean already gives the odd-dimensional density by itself. [Parity criterion](rectangular-graph-flats/Green51OddDimensionThreshold.lean) · [Balanced graphs and directional means](TYPICAL-GRAPH-DOUBLES.md)

## Why the rectangular graph avoids large flats

Fix an affine target of \(2^k\) labels. Its input coordinates span a subspace \(H\) of size at most \(2^{k+1}\). Every sum with one of these coordinates has both its inputs in a single coset of \(H\). The restrictions of a uniform function to the different cosets are independent. A coset hitting more than \(4r^2\) distinct labels supplies a forest of \(r\) independent output equations. Hitting two distinct labels already imposes two independent equations. These counts handle a crowded coset or \(r\) different cosets with multiple hits. [Projection](rectangular-graph-flats/Green51AffineProjectionGroups.lean) · [Forest count](rectangular-graph-flats/Green51ManyLocalLabels.lean) · [Coset count](rectangular-graph-flats/Green51CosetOccupancyEstimate.lean)

In the remaining case all but at most \(4r^3+1\) labels must occur in cosets that hit exactly one label. Mark each such coset by its unique label. A specified label has probability at most \(|H|/2^m\) per coset, and the expected number of its marks is at most two. Its probability of being missed is at least \(1/16\). The probability that all \(t\) specified labels occur is therefore at most \((15/16)^t\), by negative dependence of occupancy. The finite proof conditions one letter at a time by resampling words. Taking \(r=8(k+2)\) leaves enough decay to sum over the affine targets. The resulting high-density samples also satisfy the deterministic lower bound for dense subsets. Small finite checks compared the coset cases with direct sums for 142,112 graph and flat pairs and checked 40 coupon choices. [Occupancy argument](rectangular-graph-flats/Green51IndependentCoupons.lean) · [Dubhashi and Ranjan, *Balls and Bins*](https://tidsskrift.dk/brics/article/view/20006) · [Tail estimate](rectangular-graph-flats/Green51RowTailTransfer.lean) · [Dense-set lower bound and earlier construction](DENSE-SPARSE-DOUBLES.md)

The probability space is the finite set of functions with uniform weight. The unrestricted minimum in Green 51 remains open.

Independent qualification checked 318 notebook source hashes and 321 kernel objects. There were 293 prior dependency-closed receipts and 28 fresh checks, including both pinned host modules and the literal comparison. The 21 new modules matched independently compiled objects byte for byte. All 87 new declarations and 1142 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RectangularGraphFlats
~~~
