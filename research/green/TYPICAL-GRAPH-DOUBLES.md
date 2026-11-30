# Typical doubles of binary function graphs

Choose \(f:\mathbb F_2^m\to\mathbb F_2^m\) uniformly and let \(A=\{(x,f(x)):x\in\mathbb F_2^m\}\). Its size is exactly the square root of the ambient group order. Two quantities of the same sample converge in probability as \(m\to\infty\). The density of \(A+A\) tends to \(1-e^{-1/2}\), and its largest affine-flat dimension divided by \(\lfloor\log_2(2m)\rfloor\) tends to one. The result holds in any additive coordinates on the ambient cube. [Joint theorem](typical-graph-doubles/Green51BalancedDensityThreshold.lean) · [Green’s problem 51](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51)

Write \(L=\lfloor\log_2 n\rfloor\) and \(J=\lfloor\log_2(L+1)\rfloor\). For \(n=2m\) the largest affine dimension lies between \(L-3\) and \(L+J+8\) with probability tending to one. For \(2m\ge2^{28}\), at most a \(2^{-m}\) fraction of functions exceed the upper bound. For functions from \(m+1\) bits to \(m\) bits, the double density tends to \(1-e^{-1}\) in probability. [Dimension range](typical-graph-doubles/Green51TypicalGraphDimensions.lean) · [Finite upper tail](typical-graph-doubles/Green51CrowdedGraphFlatRates.lean) · [Both density limits](typical-graph-doubles/Green51TypicalGraphDoubles.lean)

For every fixed \(a<1-e^{-1/2}\) and every sufficiently large dimension \(n\) of either parity, there is an input of size \(2^{\lceil n/2\rceil}\) whose double has density at least \(a\) and largest flat dimension at most \(L+J+9\). The odd-dimensional existence proof takes the product with a full one-dimensional cube. This also gives the sharp leading coefficient one for the minimum largest dimension under a density constraint \(2^{-b(n)}\), provided \(b(n)\ge2\) eventually and \(\log(b(n)+2)=o(\log n)\). The unrestricted Green 51 question remains open. [All dimensions and density thresholds](typical-graph-doubles/Green51BalancedDensityThreshold.lean) · [Earlier \(1/512\) bound and lower estimate](DENSE-SPARSE-DOUBLES.md)

## Directional images

For a function on \(S\) inputs and \(Q\) possible outputs, each nonzero input difference splits the inputs into \(S/2\) disjoint pairs. The corresponding output differences are independent uniform draws. The double has one element at input difference zero. Its expected cardinality is therefore
\[
  1+(S-1)Q\left[1-(1-1/Q)^{S/2}\right].
\]
Daemen and Rijmen give the binomial multiplicity of a fixed output at a fixed nonzero difference in Lemma 3.3. The expectation follows already from this formula. The proof here bounds the variance of the full double density by \(1/Q\) using the first two empty-bin moments and Cauchy–Schwarz across input directions. [Daemen and Rijmen](https://cs.ru.nl/~joan/papers/JDA_VRI_Stat_2007.pdf) · [Empty-bin moments](typical-graph-doubles/Green51GraphOutputOccupancy.lean) · [Global variance](typical-graph-doubles/Green51GraphDoubleMeanSquare.lean)

## Affine flats

If a sampled double covers a prescribed flat, choose one edge for each distinct nonzero sum in the flat. Either a vertex has many neighbours, there are many vertex-disjoint pairs of adjacent edges, or almost all chosen edges form a matching. In the matching case the edge sums are distinct. A fixed sum has at most half the ambient order in unordered candidate pairs. Keeping this factor of two for every matched sum pays for the union over all affine targets. The positive-density lower bound then applies to the same double. [Edge selection](typical-graph-doubles/Green51DistinctSumMatchings.lean) · [Labelled matching count](typical-graph-doubles/Green51MatchingColorChoices.lean) · [Joint upper tail](typical-graph-doubles/Green51RandomGraphFlatTails.lean) · [Cohen and Shinkar, §3](https://eccc.weizmann.ac.il/report/2014/099/download/)

The probability space samples input functions uniformly. Alon and Zamir count distinct sumsets in the whole binary cube. Finite enumeration here compared explicit pair sums, directional fibres, the exact mean and the variance bound for all 66,068 functions in five small dimensions. [Alon and Zamir](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf)

Independent qualification checked 293 notebook source hashes and 296 kernel objects. There were 275 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 72 new declarations and 1032 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51BalancedDensityThreshold
~~~
