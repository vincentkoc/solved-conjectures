# Hyperplane exceptions above the random two-sum threshold

Let \(H\) be a fixed linear hyperplane of size \(h\ge 8\) in a binary vector space of size \(2h\). Write \(E_k\) for the number of nonsumsets containing \(H\) and exactly \(k\) points outside it. For every fixed \(\varepsilon>0\), uniformly along all integer sequences with \((2+\varepsilon)h\log h\le k^2\) and \(k\le h/2\),
\[
 E_k\sim I_k,\qquad I_k=(h-1)\binom{h/2}{k}2^k .
\]
Among these nonsumsets, the proportion whose outside row misses exactly one internal sum direction tends to one. Deleting that direction from the hyperplane gives a sumset with a root of size \(k+1\). Its largest affine flat has codimension two. The outside slice recovers the original row, giving at least \((1-o(1))I_k\) distinct examples on each such sequence. [Fixed-size limit and root count](sparse-slices/Green51SupercriticalAffineSumsets.lean) · [Affine dimension of the resulting sumset](graded-hyperplanes/Green51OneHoleCosetDimension.lean)

For \(1\le k\le h/2\) and \(0<a<1\), the finite error satisfies
\[
 0\le 1-\frac{E_k}{I_k}
 \le \frac{h}{1-a}\exp\!\left(-\frac{a^2k^2}{2h}\right).
\]
The number \(I_k\) counts incidences with a missing direction. Two distinct directions partition \(H\) into squares. Relative to the number of rows avoiding the first matching, the number avoiding both decreases with \(k\). Averaging that ratio over a binomial size gives an exact polynomial identity. The first moment of the binomial size then bounds the ratio at the specified \(k\). [Ratio monotonicity](sparse-slices/Green51MissingPairRatios.lean) · [Binomial identity](sparse-slices/Green51ThinnedSquareLaw.lean) · [Finite error](sparse-slices/Green51NormalizedSliceCount.lean)

Alon and Zamir use missing matchings to count sumsets in the binary cube. Lladser, Potočnik, Širáň and Wilson study fixed-size generating sets for diameter two in Cayley digraphs. Christofides and Markström establish the diameter-two thresholds in the independent-selector model, including the elementary abelian binary group. Here the fixed-size conclusion counts the exceptional hyperplane sets and gives the root size and largest-flat dimension after one deletion. [Alon and Zamir](https://web.math.princeton.edu/~nalon/PDFS/sumsets5.pdf) · [Lladser, Potočnik, Širáň and Wilson](https://dmtcs.episciences.org/articles/588) · [Christofides and Markström](https://arxiv.org/abs/1108.3547)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SupercriticalAffineSumsets` in the pinned Formal Conjectures Lake environment.
