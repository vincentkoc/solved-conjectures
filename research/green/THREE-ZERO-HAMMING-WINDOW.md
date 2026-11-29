# One radius above the median in odd dimension

Fix \(K\ge3\) and let \(n\) tend to infinity through odd integers. Choose \(K\) independent uniform ordered bases of \(\mathbb F_2^n\). In each basis delete a closed Hamming ball of radius \((n+1)/2\), then delete a further set \(T\) with \(2|T|<2^{\lfloor n/4\rfloor}\). Call the remaining set \(A\). With probability \(1-O_K(e^{-c_K n})\), the largest affine subspace contained in \(A+A\) has **codimension \(K\) or \(K+1\)**. The same basis tuple works for every choice of the \(K\) centres and every allowed \(T\). At the preceding radius \((n-1)/2\), the corresponding odd-dimensional codimension is one. [Two-value theorem and finite rate](three-zero-hamming-window/Green53ThreeZeroHammingWindow.lean) · [Median threshold](MEDIAN-QUOTIENT-THRESHOLD.md)

## Why at least \(K\) equations are needed

The exact sumset criterion at this radius requires at least three zero coordinates in every chart. In particular, the antipode with any two coordinates flipped is a missing difference. Consider a surjective linear map \(Q\) onto \(d\) bits. If the quotient labels of the coordinate columns of any chart occupy more than half the quotient, their pair sums fill it. Translating by the chart's antipode shows that every fibre of \(Q\) contains a missing difference. This is the two-column syndrome criterion from the theory of binary covering codes, applied to translates in the physical sumset. [Graham and Sloane, *On the Covering Radius of Codes*](https://mathweb.ucsd.edu/~ronspubs/85_01_covering_radius.pdf) · [Pair obstruction](three-zero-hamming-window/Green53PhysicalPairBlockers.lean)

For each fixed set of at most half the labels, all \(n\) independent columns land there with probability at most \(2^{-n}\). Conditioning the columns to form a basis costs a factor at most four. There are at most \(2^{2^d}\) candidate label sets and at most \(2^{dn}\) linear maps. Taking \(d=K-1\) leaves an exceptional probability at most \((4\cdot 2^{2^{K-1}})^K2^{-n}\). This lower bound on codimension applies at every radius with \(2R>n\) and permits arbitrary further deletions. [Frame count](three-zero-hamming-window/Green53ThinQuotientColumns.lean) · [Tuple estimate](three-zero-hamming-window/Green53TypicalDenseLabels.lean)

## A flat of codimension at most \(K+1\)

Take the common kernel \(H\) of the \(K\) coordinate-parity functionals. It has dimension at least \(n-K\). In odd dimension a chart word with zero or two zero coordinates has odd parity. The only missing differences that can lie in \(H\) are therefore the single-coordinate flips of an antipode. [Parity section](three-zero-hamming-window/Green53TupleParityAverages.lean)

Fix one chart. Read each of its \(n\) coordinate columns using the parity functions of the other \(K-1\) charts. For an antipodal single flip to survive, its column's string of parity bits must equal one fixed string for the whole word. For \(M=2^{K-1}\) possible strings, the sum of \(2^{\text{occupancy}}\) over all independent length-\(n\) words is exactly \((M+1)^n\) at each fixed string. Since \((1+1/M)^K<2\), the probability of any string appearing at least \(\lfloor n/K\rfloor\) times decays exponentially. The transfer to invertible bases costs at most \(4^{K-1}\) per distinguished chart. [Exact generating function](three-zero-hamming-window/Green53ParityHistogramTests.lean) · [Restriction to bases](three-zero-hamming-window/Green53FrameHistogramTransfer.lean)

Outside those exceptions, \(H\) contains at most \(n-K\) missing differences in total. In a binary space of dimension \(m\), at most \(m\) points leave some affine hyperplane disjoint from them. Applying this inside \(H\) gives a flat of dimension at least \(n-K-1\) in the actual sumset. The theorem treats complements of individual translated balls in ordered bases. The unrestricted Green 51 and Green 53 problems remain open. [Affine section proof](three-zero-hamming-window/Green53CommonParityFlats.lean)

The qualification checked 107 notebook sources and 110 kernel objects. It freshly replayed 17 objects, including the 14 new proof modules, both pinned problem modules and their type comparison. The other 93 matched earlier dependency-closed kernel receipts. All 366 distinct axiom reports used only the standard axioms, including the 43 declarations in the new modules.

## Replay

Run from the pinned formal-conjectures checkout with the notebook path in NOTEBOOK.

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green53ThreeZeroHammingWindow
~~~
