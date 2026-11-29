# The typical logarithmic correction for hyperplane popularity

Let \(G_n\) be the largest integer that every half-density subset of \(\mathbb F_2^n\) guarantees as its minimum ordered representation count on some linear subspace of codimension at most one. Put \(D_n=n-2^n/(2G_n)\). Although \(D_n/\lfloor\log_2 n\rfloor\) has every subsequential limit in \([1,2]\), it converges to \(2\) in natural density. Its mean absolute distance from \(2\) over all dimensions below \(X\) tends to zero. [Ordinary density and mean](typical-hyperplane-correction/Green51TypicalHyperplaneCorrection.lean) · [All subsequential limits](HYPERPLANE-CORRECTION-SPECTRUM.md)

For \(d\ge16\), choose the dimension uniformly from the integers \(2^d\le n<2^{d+1}\). If \(0\le r\le d-4\) is an integer, then
\[
  \frac{2^{-r}}{16}\ \le\ \Pr(D_n\le 2d-r-1)\ \le\ 360\,2^{-r}.
\]
For \(r\le d-18\), the narrower band \(2d-r-15<D_n\le2d-r-1\) has probability at least \(2^{-r}/32\). The mean of \(|D_n-2d|\) is at most \(724\), uniformly in \(d\). In particular the number of dimensions with \(D_n\) below a threshold \(\alpha d\) has order \(2^{(\alpha-1)d}\) for every fixed \(1<\alpha<2\). [Tail bounds](typical-hyperplane-correction/Green51HyperplaneDeficitTails.lean) · [Band counts](typical-hyperplane-correction/Green51DimensionCorrectionBands.lean) · [Dyadic means](typical-hyperplane-correction/Green51TypicalDimensionMeans.lean)

Two arguments give the matching powers. If \(2(n+1-T)G_n\le2^n\), a half-density input fails at the next integer above \(G_n\). A shortest odd circuit in its directions with few representations supplies integers \(t,b\), with \(t\le T\), such that \(|(n+1-t)b-2^t|\) is small. For each \(t\), at most \(4\cdot 2^t/2^d\) positive integers \(b\) are available. Each \(b\) permits at most \(40(T-t)+5\) dimensions. Summing over \(t\) gives the upper count. For the lower count, take \(s=T-2\). For each \(b\) in a short interval around \(2^{s-d}\), use a rounded addressing construction with \(s\) address bits and \(\lceil 2^s/b\rceil\) data bits. These dimensions are distinct and each realizes the required bound on \(G_n\). [Circuit witness](typical-hyperplane-correction/Green51ExtremalCircuitWitness.lean) · [Upper count](typical-hyperplane-correction/Green51DimensionWindowCounts.lean) · [Constructed dimensions](typical-hyperplane-correction/Green51LowerDimensionCounts.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TypicalHyperplaneCorrection` from the pinned Formal Conjectures environment.
