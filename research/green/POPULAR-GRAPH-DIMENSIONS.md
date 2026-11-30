# Affine subspaces of popular sums in a random binary graph

Let \(n=x+m\) with \(x=m\) or \(x=m+1\). Choose a uniform function \(f:\mathbb F_2^x\to\mathbb F_2^m\) and transport its graph \(A\) to \(\mathbb F_2^n\) by any fixed linear chart. Thus \(|A|=2^{\lceil n/2\rceil}\). Write \(P_h(A)=\{z:|A\cap(z+A)|\ge h\}\), where each representation is ordered. Write \(D(S)\) for the greatest dimension of an affine subspace contained in \(S\).

For every positive integer schedule \(H=H(n)\) with \(\log H=o(\log n)\), the **same graph** satisfies
\[
  \max_{1\le h\le H}
  \left|\frac{D(P_h(A))}{\lfloor\log_2 n\rfloor}-1\right|
   \longrightarrow 0 \qquad\text{in probability}.
\]
The dimensions can alternate in parity and the chart can vary with the dimension. In particular the estimate holds for a threshold selected after observing the graph, provided it stays in the stated range. The pinned Green 51 question concerns the worst case over all eligible input sets. [Simultaneous limit](popular-graph-dimensions/Green51PopularGraphDimensions.lean) · [Ordered representatives in a graph](popular-graph-dimensions/Green51PhysicalPopularRows.lean)

## Finite estimate

Set \(L=\lfloor\log_2 n\rfloor\), \(b=(j+2)2^j\) and \(0\le j<x\). For \(n\ge2^{40}\), outside a fraction at most \((8\cdot2^b+1)/2^m\), all thresholds \(1\le h\le2^{j+1}\) satisfy
\[
 L-\lfloor\log_2(b+5)\rfloor-1
 \le D(P_h(A)) \le L+\lfloor\log_2(L+1)\rfloor+14.
\]
The left-hand loss is at most \(j+\lfloor\log_2(j+7)\rfloor+2\). The upper estimate follows by inclusion in the ordinary graph sumset. The lower estimate comes from a density bound for the popular set itself. [Finite dimension estimates](popular-graph-dimensions/Green51SimultaneousPopularFlats.lean) · [Threshold cost](popular-graph-dimensions/Green51MultiplicityBudgets.lean) · [Ordinary graph sumsets](RECTANGULAR-GRAPH-FLATS.md)

## Row multiplicities

A nonzero input difference \(a\) partitions the domain into pairs \(\{t,t+a\}\). Their \(2^{x-1}\) output differences are independent and uniform. Divide the pairs into \(2^j\) groups of equal size. Every output seen in all groups supplies at least \(2^{j+1}\) ordered representations of the corresponding sum. The proof counts single-bin hits in one group exactly and bounds the joint frequency for two distinct bins by the product of the two individual frequencies. Independence between groups preserves that inequality. Chebyshev’s inequality then controls the number of common output bins. [Paired graph coordinates](popular-graph-dimensions/Green51PopularRowCharts.lean) · [Common-bin counts](popular-graph-dimensions/Green51RepeatedOutputBins.lean) · [Lower tail](popular-graph-dimensions/Green51CommonOutputTail.lean)

The different input rows share graph values. Double counting the deficient rows suffices to prove that \(P_{2^{j+1}}(A)\) has density at least \(2^{-b-3}\), apart from a fraction at most \(8\cdot2^{b-m}\) of all functions. Applying the notebook’s deterministic affine-subspace bound to this popular set gives the lower dimension estimate. [Row count](popular-graph-dimensions/Green51CountingPopularRows.lean) · [Popular-set density](popular-graph-dimensions/Green51GraphPopularityLowerBound.lean) · [Deterministic bound](sparse-flat-matchings/Green51SparseFlatAsymptotic.lean)

Sanders discusses popular differences at fixed positive input density. The present calculation concerns absolute ordered counts in graphs of square-root size. Daemen and Rijmen describe fixed-row distributions of differences. Dubhashi and Ranjan develop the general negative-dependence theory for occupancy counts. The argument here proves the pairwise inequality it uses by finite counting. [Sanders, *Popular difference sets*](https://combinatorialpress.com/article/ojac/vol5/Sanders1_2010.pdf) · [Daemen and Rijmen, *Probability distributions of correlation and differentials*](https://d-nb.info/1365048675/34) · [Dubhashi and Ranjan, *Balls and bins*](https://www.brics.dk/RS/96/25/BRICS-RS-96-25.pdf)

Independent enumeration checked all 66,068 graphs at five small pairs of dimensions. For maps from three input bits to two output bits, the largest affine dimension at threshold four is three for 54,784 maps and two for 10,752 maps. At threshold eight it is three for 256 maps, one for 5,376 and zero for 59,904.

Independent qualification checked 325 notebook source hashes and 328 kernel objects. There were 303 prior dependency-closed receipts and 25 fresh checks, including both pinned host modules and the literal comparison. The 13 new modules matched independently compiled objects byte for byte. All 55 new declarations and 1174 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PopularGraphDimensions
~~~
