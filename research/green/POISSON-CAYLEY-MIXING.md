# Poisson mixing between vertex sets in a binary cube

Choose an \(s\)-element subset \(A\) uniformly from \(\mathbb F_2^n\), and write \(N=2^n\). Let \(K_A(z)=\lfloor|A\cap(z+A)|/2\rfloor\), the count of unordered representations at each nonzero \(z\). The convention at zero gives \(K_A(0)=\lfloor s/2\rfloor\). Suppose \(n,s\to\infty\) with \(s^2/(2N)\to\lambda\ge0\). Given \(\varepsilon>0\), there are positive \(c,C\) such that outside a fraction at most \(C\exp(-cN/s)\) of all \(s\)-subsets, eventually
\[
\left|
 \frac{\#\{(u,v)\in U\times V: K_A(u+v)\in J\}}{N^2}
 - \frac{|U||V|}{N^2}\Pr\{\mathrm{Pois}(\lambda)\in J\}
\right|<\varepsilon
\]
simultaneously for **every** pair of vertex sets \(U,V\) and finite \(J\subseteq\mathbb N\). Each choice may depend on \(A\). Where \(|U||V|\ge\alpha N^2\), division by the rectangle area bounds the conditional error by \(\varepsilon/\alpha\). In particular, the ordinary adjacency condition \(u+v\in A+A\) has density \(1-e^{-\lambda}\) on every rectangle of fixed positive area, with ordered pairs counted throughout. The host comparison uses the literal sumset and representation count of the pinned Green 51 cube. [Uniform-slice histogram](UNIFORM-POISSON-HISTOGRAM.md)

There is also a finite bound with its exact center. Write \(p_0=2^s\binom{N/2}{s}/\binom Ns\), the probability a specified nonzero sum is absent. For \(n\ge2,\ 2\le s\le N,\ s^2\le KN,\ 1/N\le\delta\le4K\), the fraction of sets admitting \(U,V\) with
\[
\left|\frac{\#\{(u,v)\in U\times V:u+v\in A+A\}}{N^2}
      -\frac{|U||V|}{N^2}(1-p_0)\right|\ge3\delta
\quad\text{is at most}\quad
2N\exp\!\left(-\frac{\delta^2 N}{16Ks}\right).
\]
For example, with \(K\) fixed and \(s\) of order \(\sqrt N\), a sufficiently large multiple of \(N^{-1/4}\sqrt{\log N}\) bounds the absolute error for all rectangles with probability tending to one.

Exchanging a single sample point changes a bounded spatially weighted atom count by at most \(2s\). The fixed-size sampling estimate applies to all \(N\) binary character rows. Walsh inversion and Parseval turn their bounds into a common bound for the rectangles. A finite initial segment of Poisson atoms accounts for the remaining truncation uniformly over the requested events. The spectral step is the classical expander mixing argument of Alon and Chung. [Alon and Chung, *Explicit Construction of Linear Sized Tolerant Networks*](https://doi.org/10.1016/S0167-5060(08)70766-0)

The declarations are `Green51PoissonCayleyMixing.exponential_rate`, `original`, `sumset_mixing` and `finite_edge_tail`. An independent integer calculation enumerated all 276 subsets in dimensions one through three. It checked spectral bounds for 1,336 sample-and-atom choices, covering 83,898,496 ordered rectangles by extremizing over the second set. At \(N=8,s=4\), the exact missing probability is \(8/35\). The maximum ordinary edge discrepancy from this center is \(19/70\) for \(\{0,1,2,3\}\) and \(29/280\) for \(\{0,1,2,4\}\), in binary coordinates.

Independent qualification checked 467 notebook source hashes and 470 kernel objects. There were 452 prior dependency-closed receipts and 18 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 64 new declarations and 1720 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FiniteSumsetEdgeDensity
~~~
