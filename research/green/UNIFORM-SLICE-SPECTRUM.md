# Joint representation counts on a fixed-size binary cube slice

Choose \(A\) uniformly from all \(s\)-element subsets of \(V=\mathbb F_2^n\), and put \(N=2^n\). For each \(a\in V\), let \(r_A(a)=|\{x\in A:x+a\in A\}|\). These are ordered representations. For any distinct nonzero \(a,b\), the number of such subsets with \(r_A(a)=r\) and \(r_A(b)=t\) is
\[
 [z^s u^r v^t]\left(1+4z+(2+2u^2+2v^2)z^2+4u^2v^2z^3+u^4v^4z^4\right)^{N/4}.
\]
Division by \(\binom Ns\) gives the joint probability whenever \(s\le N\). The zero direction has \(r_A(0)=s\). [Fixed-size law](uniform-slice-spectrum/Green51UniformSliceSpectrum.lean) · [Coefficient proof](uniform-slice-spectrum/Green51JointSliceCoefficients.lean)

For any real weight \(w\), the same polynomial determines the mean and variance of \(\sum_{a\ne0} w(r_A(a))\). Write \(J(g)\) for the sum of the coefficients in the display at size \(s\), weighted by \(g(r,t)\) and divided by \(\binom Ns\). The first moment is \((N-1)J(w(r))\). The second is
\[
 (N-1)J(w(r)^2)+(N-1)(N-2)J(w(r)w(t)).
\]
In particular \(w(r)=\mathbf1_{r\ge h}\) gives every popular-layer cardinality away from zero. For the full layer, add \(\mathbf1_{s\ge h}\) to the mean. Its variance is unchanged because the extra term is deterministic on the slice. [Moment formulas](uniform-slice-spectrum/Green51SliceSpectrumMoments.lean)

Setting the edge variables to zero recovers the notebook's earlier omission counts. For one omitted nonzero sum the count is \(2^s\binom{N/2}{s}\). For two it is \([z^s](1+4z+2z^2)^{N/4}\). For example, on the four-element slice of the 16-point cube the mean of \(|A+A|\) is \(88/13\) and the variance is \(108/169\). A separate exhaustive calculation compared every pair of directions and every subset in dimensions two, three and four, covering 6,886,704 cases. [Earlier graded omission theorem](GRADED-HYPERPLANE-EXCEPTIONS.md)

Alon and Zamir use independence in binary Cayley graphs to encode missing sums. Two independent directions split the cube into four-point cosets. Recording the size and both ordered edge counts in each of the sixteen subsets of one coset gives the polynomial above. Multiplication over cosets retains exact cardinality. The earlier graph calculations sample functions with one occupied point per input. Here every subset of the prescribed cardinality receives equal probability. Green 51's extremal affine-dimension question remains open. [Alon and Zamir, *Sumsets in the Hypercube*, Lemma 3](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf) · [Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Independent qualification checked 319 notebook source hashes and 322 kernel objects. There were 308 prior dependency-closed receipts and 14 fresh checks, including both pinned host modules and the literal comparison. The 7 new modules matched independently compiled objects byte for byte. All 29 new declarations and 1151 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51UniformSliceSpectrum
~~~
