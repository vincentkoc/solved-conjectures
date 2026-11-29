# Linear partners for one-hole root fibres

Let \(B\) be a row in a finite binary vector space, with just one missing sum \(u\ne0\). Square the set with rows \(\{0\}\) and \(B\). If a root of this square has fewer than \(|B|+1\) elements and has fibre sizes \(c\le d\), then
\[
  4cd+c+d\le c^2+d^2+4,\qquad d>(2+\sqrt3)c.
\]
Conversely, for every \(c\in\{4,8\}\cup[10,\infty)\) and every integer \(d\ge40c\), such a root exists in some binary cube. This improves the sufficient threshold \(160c^2\). The interval between the necessary and sufficient ratios remains open. [Linear realization](reciprocal-derivatives/Green51LinearFibrePartners.lean) · [Separation](reciprocal-derivatives/Green51LinearFibreSpectrum.lean) · [Original fibre spectrum](ROOT-FIBRE-SIZES.md)

Write \(C,D\) for the root fibres. Their cross-sum has \(cd=|B|\) elements. The missing direction pairs off the ambient space, which therefore has order at least \(2cd\). The self-sums of \(C,D\) cover every point except \(u\), share zero, and each have at most one plus the number of unordered pairs of distinct elements. Combining these counts gives the necessary inequality. [Direct products](root-orbits/Green51DirectRootFibres.lean) · [Counting self-sums](Green51FaithfulSumLifts.lean)

## An exact binary dimension bound

For \(n\ge2\), the least positive \(k\) for which some \(f:\mathbb F_2^k\to\mathbb F_2^n\) takes every derivative value \(f(x)+f(x+w)\) at every nonzero displacement \(w\) equals \(n+2\). The construction also makes \(f\) onto. [Least dimension](reciprocal-derivatives/Green51LeastDerivativeDomain.lean)

Identify the output with the field \(E\) of order \(2^n\). Tag four copies of \(E\) by \(\mathbb F_2^2\). The zero tag carries the zero function. The other three carry \(a/x\), with \(0^{-1}=0\) and scales \(1,s,1+s\) for \(s\notin\{0,1\}\). A change of tag pairs the zero function with a bijection. For a nonzero within-tag shift \(y\) and a desired nonzero difference \(b\), at least one \(a/(by)\) is in the image of \(t\mapsto t^2+t\), an index-two additive subgroup. Solving this quadratic gives the required pair at \(x=yt\). Placing these labels on the two axes and extending their partial support realizes each prescribed partner size. [Reciprocal identities](reciprocal-derivatives/Green51ReciprocalDifferences.lean) · [Four tags](reciprocal-derivatives/Green51FourReciprocalCharts.lean) · [Partial supports](reciprocal-derivatives/Green51ReciprocalAxisSeeds.lean)

Every derivative fibre contains pairs \(x,x+w\), ruling out \(k<n+1\). At \(k=n+1\) every derivative would take each output exactly twice. The impossibility is a special case of Nyberg's vectorial bent dimension bound. The Lean proof uses character orthogonality and parity directly. Nyberg also studied the differential distribution of the binary inverse map. [Character counts](reciprocal-derivatives/Green51DerivativeCharacterCounts.lean) · [Parity obstruction](reciprocal-derivatives/Green51TwoPreimageObstruction.lean) · [Nyberg, *Perfect nonlinear S-boxes*](https://doi.org/10.1007/3-540-46416-6_32) · [Nyberg, *Differentially uniform mappings for cryptography*](https://doi.org/10.1007/3-540-48285-7_6)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51LinearFibreSpectrum` in the pinned Formal Conjectures Lake environment.
