# Affine dimension across all representation thresholds

Let \(n=x+m\) with \(m\le x\le m+1\). Choose a uniform function from the binary \(x\)-cube to the binary \(m\)-cube, and let \(A\) be its graph in any fixed linear chart of \(\mathbb F_2^n\). For each \(h\ge1\), let \(D_h\) be the greatest affine dimension inside
\[
 \{z:|A\cap(z+A)|\ge h\}.
\]
The count uses ordered representations. The pinned convention gives the empty set dimension zero.

Set \(L=\lfloor\log_2 n\rfloor\) and \(J=\lfloor\log_2(L+1)\rfloor\). For \(n\ge2^{40}\), outside a fraction at most \(10(L+1)2^{-\lfloor m/2\rfloor}\) of all functions, the **same graph at every positive integer threshold** satisfies
\[
 \left|D_h-\max(0,L-\lfloor\log_2 h\rfloor)\right|\le5J+64.
\]
The interval includes thresholds chosen after observing the graph. In particular, if \(h=n^{\gamma+o(1)}\) with fixed \(\gamma\ge0\), then \(D_h/L\) tends in probability to \(\max(0,1-\gamma)\). At \(\gamma=1/2\) the leading dimension is half the ordinary sumset value. [All thresholds and the polynomial law](polynomial-popular-flats/Green51PolynomialPopularFlats.lean) · [Normalized uniform convergence](polynomial-popular-flats/Green51PopularProfileLimits.lean) · [Subpower thresholds](POPULAR-GRAPH-DIMENSIONS.md)

## Counting representations in one candidate flat

Project a target flat of dimension \(k\) to the input cube. Its projection spans a linear group \(H\) of size at most \(2^{k+1}\). The cosets of \(H\) give independent restrictions of the random function. At most one vertical label in the target can occur in the sumset. If the target is entirely popular, its remaining labels require at least \(h(2^k-1)\) **oriented edges** across the cosets. Counting each label’s actual representatives preserves this factor \(h\). [Local edge counts](polynomial-popular-flats/Green51LocalDerivativeMass.lean) · [Transport in an arbitrary chart](polynomial-popular-flats/Green51ProjectedPopularTargets.lean)

Choose \(r=8(k+2)\). A coset with more than \(4r^2\) active edges gives a forest of \(r\) independent edge equations. If no coset has that many edges, the target needs many occupied cosets. The exponential moment at base two for their count has the exact numerator \((N+B)^M\), where \(N\) is the number of words on one coset, \(B\) the number which contribute an edge, and \(M\) the number of cosets. The expected number of occupied cosets is at most twice the target size. Combining these bounds and summing over the target flats gives the upper dimension estimate. [Exponential moment](polynomial-popular-flats/Green51BlockExponentialCounts.lean) · [Single-flat bound](polynomial-popular-flats/Green51WeightedFlatFrequency.lean) · [Count over all flats](polynomial-popular-flats/Green51PopularFlatUpperTail.lean)

For small thresholds the ordinary sumset already gives the required upper bound. For the lower bound, common output bins in independent groups of paired inputs give enough popular sums to force an affine subspace. There are only \(L+1\) dyadic levels to check. Monotonicity supplies both adjacent estimates inside each dyadic interval and extends the upper bound to all higher thresholds. [Dyadic estimates](polynomial-popular-flats/Green51DyadicPopularProfile.lean) · [Simultaneous finite bound](polynomial-popular-flats/Green51AllThresholdRankBounds.lean)

Sanders discusses popular differences for inputs of fixed positive density. Daemen and Rijmen study the distribution of individual derivative counts of random functions. The statement above describes the largest affine flat simultaneously in the upper level sets of these counts for a graph of size \(2^{\lceil n/2\rceil}\). Green’s canonical extremum ranges over arbitrary input sets. [Sanders, *Popular difference sets*](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf) · [Daemen and Rijmen, *Probability distributions of correlation and differentials*](https://d-nb.info/1365048675/34).

Independent enumeration on the four-dimensional cube checked all 78,592 pairs of a two-bit graph and an affine flat. In 7,424 pairs the entire flat had positive multiplicity. The total local edge count agreed with the ordered representative count on the nonvertical labels in every case, and the occupied-coset exponential moment agreed exactly for each of the 307 flats.

Independent qualification checked 338 notebook source hashes and 341 kernel objects. There were 325 prior dependency-closed receipts and 16 fresh checks, including both pinned host modules and the literal comparison. The 13 new modules matched independently compiled objects byte for byte. All 56 new declarations and 1230 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PolynomialPopularFlats
~~~
