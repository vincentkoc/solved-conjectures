# The entropy threshold for mixed-sumset menus

For every \(\eta>0\) there are growing binary groups \(G\), sample sizes \(b\to\infty\), and prescribed menus of fewer than \(e^{\eta b}\) linear subspaces \(A\), all of size \(|G|/b\), with two properties. Every \(b\)-set \(B\) admits a choice of \(A\) for which the representation histogram of \(B+A\) has total variation distance at least \(c_\eta>0\) from \(\operatorname{Pois}(1)\). For a uniform \(b\)-set, with probability tending to one there is a choice with
\[
 |B+A|/|G|<1-e^{-1}-d_\eta,\qquad d_\eta>0.
\]
The two choices of \(A\) may differ. The preceding mixed-sumset theorem gives simultaneous convergence for every menu of size \(\exp(o(b))\) whenever \(a,b\to\infty\) and \(ab/|G|\to1\). Together these results locate the threshold for a guarantee over all groups and menus. [Positive-rate construction](sharp-mixed-sumset-menus/Green51AdaptiveMenuThreshold.lean) · [Subexponential upper bound](MIXED-SUMSET-PROFILES.md)

Fix an integer \(h>0\), put \(\delta=2^{-h}\), \(\ell=2h+6\), and take \(m=2^{h+6+r}\), \(b=2^hm=2^{\ell+r}\). In \(G=\mathbb F_2^{m+\ell}\times\mathbb F_2^r\) use the kernels of surjections onto \(\mathbb F_2^\ell\) from the first factor, times zero in the second. Their size is \(a=2^m\), with \(ab=|G|\). There are at most \(2^{(m+\ell)\ell}\) subspaces in the menu. The upper bound for the logarithm of its size divided by \(b\) tends to \(\ell(\log 2)/2^h\) as \(r\to\infty\). Choose \(h\) so this is below \(\eta\). [Size and compression](sharp-mixed-sumset-menus/Green51ThinTemplateCatalogues.lean) · [Entropy estimate](sharp-mixed-sumset-menus/Green51TemplateMenuEntropy.lean)

Every \(m\)-subset \(P\) of \(B\) has first coordinates of rank at most \(m\). Choose a kernel containing them. Then \(P+A\) uses at most \(2^{-\ell}|G|\) group elements, although pairs from \(P\times A\) contribute exactly \(\delta|G|\) representations. Truncating the histogram at \(J=8/\delta\) leaves first moment at most \(1-7\delta/8\). The unit Poisson law has truncated first moment at least \(1-\delta/8\). One may take \(c_\eta=\delta/[4J(J+1)]\). [Truncated representation counts](sharp-mixed-sumset-menus/Green51TruncatedRepresentationMass.lean) · [Every-sample bound](sharp-mixed-sumset-menus/Green51ForcedHistogramLoss.lean)

For the sumset density estimate, mark \(m\) sampled labels and choose the kernel using only those labels. For a fixed kernel, a uniform sample of the remaining size has sumset density concentrating at \(1-e^{-(1-\delta)}\), uniformly in the choice of the single kernel. Double-counting disjoint pairs transfers this to the original fixed-size sample. The transfer costs a factor at most two since \(2m(b-m)\le |G|\). Adding the marked part gives \(d_\eta=\delta/8\). [Disjoint sampling](sharp-mixed-sumset-menus/Green51DisjointSliceCost.lean) · [Density estimate](sharp-mixed-sumset-menus/Green51SubspaceMenuDensityLoss.lean)

The cosets of a kernel are the buckets of a linear map. Alon, Dietzfelbinger, Miltersen, Petrank and Tardos study the largest bucket for fixed labels and a random linear hash function. Here the menu is fixed in advance and a kernel is selected after the labels are known. The conclusion concerns the full representation histogram and the occupied fraction. [Linear Hash Functions](https://web.math.princeton.edu/~nalon/PDFS/linhash13.pdf)

Independent finite checks covered 42,304 examples of subspace compression, 10,024 truncated-moment inequalities and 36 split-count tests. The original Green 51 worst-case affine-dimension question remains open.

The replay used the 283 compiler-resolved Formal Conjectures sources at the campaign pin. After the live checkout advanced, the original two Green host objects were regenerated from those sources and matched their previous hashes. Four changed or dependent library objects came from a separately kernel-replayed copy of the pin. The other 277 imported modules matched all 1,385 original component hashes recorded in their Lake traces.

Independent qualification checked 488 notebook source hashes and 491 kernel objects. There were 474 prior dependency-closed receipts and 17 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 65 new declarations and 1818 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51AdaptiveMenuThreshold
~~~
