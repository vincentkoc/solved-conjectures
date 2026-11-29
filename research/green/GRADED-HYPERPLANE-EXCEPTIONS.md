# Counting exceptional sets by their size outside a hyperplane

Let \(H\) be a linear hyperplane of size \(h\ge8\) in a binary vector space. Let \(E_k\) count the sets containing \(H\) with exactly \(k\) points outside it that cannot be written as \(A+A\). Put \(m=h/2\) and write \([x^k]P\) for the coefficient of \(x^k\). For every \(k\), including the endpoints,
\[
 E_k+\mathbf 1_{k=0}=(h-1)\binom{m}{k}2^k-
 \binom{h-1}{2}[x^k]\,(1+4x+2x^2)^{h/4}+R_k,
\]
where
\[
 0\le R_k\le \binom{h-1}{3}[x^k]\,(1+8x+16x^2+8x^3+2x^4)^{h/8}.
\]
A binary coordinate change puts any chosen hyperplane in the form used in the proof. The formal count uses actual sets in this chart, with existence of a finite sumset root as the membership test. [The fixed-size count](graded-hyperplanes/Green51GradedHyperplaneExceptions.lean) · [Membership in the counted family](boundary-pairs/Green51SelectedOuterRows.lean)

An outside row \(B\) gives a sumset precisely when \(B\) is empty or \(B+B=H\). A missing direction forbids both endpoints of any edge of a perfect matching from belonging to \(B\). Two distinct directions give disjoint squares. A third direction gives cubes when independent of the first two, and complete four-vertex graphs when it is their sum. Their independence polynomials count rows of each size. Inclusion–exclusion through three directions gives the bounds. Alon and Zamir use the single-direction matching and the singleton-root construction in their enumeration of binary sumsets. [Graded direction counts](graded-hyperplanes/Green51GradedCubesAndTriangles.lean) · [Alon and Zamir, *Sumsets in the Hypercube*](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf)

## The largest exceptional outside row

Every exceptional row has size at most \(m\). At that size the expansion becomes
\[
 E_m=(h-1)2^{h/2}-\binom{h-1}{2}2^{h/4}+R_m,\qquad
 0\le R_m\le\binom{h-1}{3}2^{h/8}.
\]
In particular \(R_m/2^{h/4}\to0\). Exhaustive enumeration gives \(E_m=6,70,2790\) at \(h=4,8,16\), respectively. [Finite endpoint](graded-hyperplanes/Green51HalfSizeExceptions.lean) · [Remainder limit](graded-hyperplanes/Green51MaximalSliceAsymptotic.lean)

## Sumsets with largest flat of codimension two

Write \(N=2h\) and \(n=\log_2 N\). There are at least
\[
 (h-1)2^{h/2}-2\binom{h-1}{2}2^{h/4}
\]
distinct sumsets with a root of size exactly \(N/4+1\) and largest affine subspace of dimension exactly \(n-2\), in the sense of the canonical `maxCosetDim`. For every row \(B\) with \(B+B=H\setminus\{u\}\), deleting \(u\) from the hyperplane gives the square of the singleton together with the off-hyperplane copy of \(B\). The resulting sumset misses a point of every affine hyperplane in the ambient space. Inside \(H\), a linear hyperplane avoiding \(u\) gives the dimension lower bound. The off-hyperplane slice recovers \(B\), so distinct rows yield distinct sumsets. [Exact affine dimension](graded-hyperplanes/Green51OneHoleCosetDimension.lean) · [Root size and number of distinct outputs](graded-hyperplanes/Green51ManyQuarterSizeRoots.lean)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MaximalSliceAsymptotic Green51ManyQuarterSizeRoots` in the pinned Formal Conjectures Lake environment.
