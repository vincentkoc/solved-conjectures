# Graph patterns in the sumset of a uniform binary sample

Take \(A\) uniformly on the \(s\)-element subsets of \(\mathbb F_2^n\), let \(N=2^n\), and assume \(n,s\to\infty\) with \(s^2/(2N)\to\lambda\ge0\). Label each pair of vertices \(x,y\) by \(K_A(x+y)=\lfloor |A\cap(x+y+A)|/2\rfloor\). For a finite simple graph, each edge can request any finite set of labels or its complement. With at most \(m\) edge requests, the fraction of vertex maps meeting every request differs by less than \(\varepsilon\) from the product of the requested Poisson probabilities, outside an exceptional fraction \(C\exp(-cN/s)\) of samples. Here \(m,\varepsilon\) are fixed. One exceptional family covers every graph, every choice of label sets and both kinds of request. All can depend on the observed sample. [Uniform counts between vertex sets](POISSON-CAYLEY-MIXING.md)

For injective maps, normalized by \(N^v\) on a \(v\)-vertex pattern, the additional error is at most \(\binom v2/N\). In particular the count of ordered triangles on distinct vertices of the ordinary sumset graph, divided by \(N^3\), converges in probability to \((1-e^{-\lambda})^3\). At the smallest power of two above or equal to \(\sqrt N\), this is \((1-e^{-1/2})^3\) in even dimension and \((1-e^{-1})^3\) in odd dimension. The three binary differences around each triangle always add to zero.

For finite samples put \(p=1-2^s\binom{N/2}{s}/\binom Ns\). Assume \(n,s\ge2,\ s\le N,\ s^2\le KN,\ 1/N\le\delta\le4K\). Even when the edge budget \(m\) varies, the fraction of samples admitting any ordinary adjacency pattern with error at least \(3(m+1)\delta\) is at most \(2N\exp(-\delta^2N/(16Ks))\). An adjacency request contributes \(p\) to its product and an absence request contributes \(1-p\).

The counting step follows the classical relation between cut discrepancy and subgraph counts. Freeze every label except the endpoints of one edge. Simplicity ensures that every other edge constrains at most one of the two unfrozen labels. Their admissible choices form a rectangle. Replacing that edge by its requested probability costs at most the cut discrepancy, and induction sums these errors. [Chung, Graham and Wilson, *Quasi-random graphs*](https://mathweb.ucsd.edu/~ronspubs/89_05_quasi_graphs.pdf)

The declarations are `Green51PoissonPatternCounts.original`, `exponential_rate`, `finite_patterns`, `injective_error` and `triangle_limit`. The final comparisons use the pinned binary cube, literal sums and injective maps on three vertices. Independent finite enumeration checked 196,581 graph-and-sample choices against 1,157,708 explicit vertex assignments in dimensions one through three, including every combination of required, forbidden and unspecified edges. In dimension three the four-point sets \(\{0,1,2,3\}\) and \(\{0,1,2,4\}\) produce respectively 48 and 192 ordered triangles on distinct vertices.

Independent qualification checked 479 notebook source hashes and 482 kernel objects. There were 467 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 11 new modules matched independently compiled objects byte for byte. All 54 new declarations and 1777 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51UniformSumsetPatterns
~~~
