# Which quadratic colour erasures leave the most common differences?

Let \(d\ge0\) and \(n=\binom{d+2}{2}\). A single balanced partition of \(\mathbb F_2^n\) by \(d+1\) quadratic coordinates has label types \(0,\ldots,d\). Type zero contains two labels. Type \(i>0\) contains \(2^i\) labels. Choose any collection of labels containing at least one of the two labels of type zero. For each \(1\le i\le d\), record whether the selection meets type \(i\). These \(d\) bits determine the number of directions common to every selected \(A_y+A_y\), including the multiplicities described below. [Quadratic maps and label counts](quadratic-type-erasure-spectra/Green53ExactMaskModels.lean) · [Numbered partitions](quadratic-type-erasure-spectra/Green53QuadraticErasureExtrema.lean)

For a fixed number \(r\le d\) of missed types, missing the first \(r\) minimizes the common intersection size. Missing the last \(r\) maximizes it. Both occur in the same partition, and the maximum is
\[
2^{\sum_{i=0}^{r-1}(d-r+1+i)}.
\]
Moving an erasure one place later across a retained type strictly increases the count, even when other types before and after the pair are erased. The parameter \(r\) counts types. Their numbers of individual labels vary with position. [Exchange identity](quadratic-type-erasure-spectra/Green53ErasurePositionExchange.lean) · [Both extremal selections](quadratic-type-erasure-spectra/Green53RankScheduleBounds.lean)

## Counting all the derivative sizes

For a surviving direction \(h\), write \(m=|\{q(x)+q(x+h):x\in\mathbb F_2^n\}|\). Start with one direction at \(m=1\). Before type \(i\), put \(N=2^i\). Each direction of size \(m\) gives \(m\) extensions of the same size. If type \(i\) is erased it also gives \(N-m\) extensions of size \(2m\). This counts the entire distribution of \(m\). In particular the first and last erasure schedules attain simultaneous minima and maxima for the number at each size. [Positive transition](quadratic-type-erasure-spectra/Green53RankWeightTransitions.lean) · [Coordinatewise bounds](quadratic-type-erasure-spectra/Green53SortedErasureSchedules.lean)

The type-zero assumption keeps at least one old fibre at each step. A surviving difference then has zero among its derivative values. Its derivative image is a linear space because the derivative of a quadratic map is affine. Passing to \((a,t,x)\mapsto(a,q(x)+at)\) adds a column \(b\). A retained type requires \(b\) in the old space. An erased type allows every column, and adding one outside doubles the number of derivative values. When two adjacent steps are interchanged, the later erasure contributes exactly \(m^2\) extra extensions at size \(2m\) for each original direction of size \(m\). Subsequent steps have nonnegative coefficients. [Derivative spaces](quadratic-type-erasure-spectra/Green53AttainedDerivativeSpaces.lean) · [Coset sizes](quadratic-type-erasure-spectra/Green53DoubledDerivativeCosets.lean) · [One representative per observed type](quadratic-type-erasure-spectra/Green53SelectorTypeSaturation.lean)

The preceding geometry result computes both flat dimensions for deleting one specified type. This result allows any pattern among the outer types. Green 53 asks for a flat in one doubled cell of an arbitrary partition. [Single-type geometry](QUADRATIC-ERASURE-GEOMETRY.md) · [Pinned Green 53](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/53.lean)

A finite comparison checked all 31 schedules through five output bits and all 17 adjacent exchanges. It used 33,620,498 direct derivative evaluations, and the same number of ordered within-cell pairs to form the original doubled cells. The ordinary replay entry point is Green53QuadraticErasureExtrema.
