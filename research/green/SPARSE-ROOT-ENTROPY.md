# Sparse one-hole rows with a second root orbit

Let \(H=\mathbb F_2^{n+3}\), \(h=|H|\), and take a uniform \(k\)-element row \(B\subseteq H\), conditional on \(B+B\) missing exactly one element. In \(\mathbb F_2\times H\), let \(T_B\) be the square of the set with rows \(\{0\}\) and \(B\). If \(4\mid k\), \(k/\sqrt h\to\infty\) and \(k/h\to0\), then
\[
 \frac{\log\Pr(T_B\text{ has a second translation orbit of roots}\mid B+B\text{ misses one sum})}{k\log(h/k)}
 \longrightarrow -\frac34 .
\]
At the critical window \(k^2/(2h)-\log h\to t\in\mathbb R\), the conditional fraction is \(h^{-(3/8+o(1))k}\). Each distinct row gives a distinct modified sumset. [Conditional limit](sparse-root-entropy/Green51SparseConditionalEntropy.lean) · [Critical coefficient](sparse-root-entropy/Green51CriticalRootOrbitScarcity.lean) · [Two-orbit criterion](dense-root-count/Green51DistinctRootOrbits.lean)

Write \(m=h/8\), \(d=k/4\) and \(L=\log(m/d)=\log(h/k)-\log 2\). Let \(A\) count the rows where the smaller root attains \(d+4\), \(N\) count all rows with a second orbit, and \(U\) count the whole one-hole population. Then \(\log A\sim\log N\sim dL\) and \(\log U\sim4dL\). All three counts are eventually positive. The same rate holds for any count between \(A\) and \(N\). [Sparse counts](sparse-root-entropy/Green51SparseRootEntropyLaw.lean) · [Population and conditional fraction](sparse-root-entropy/Green51SparseConditionalEntropy.lean)

The upper bound records the two root fibres. The smaller has at most \(\lfloor\sqrt k\rfloor\) points, and the larger has at most \(d\). The cost of recording the smaller fibre has logarithm \(o(k)\). The binomial coefficient for the larger fibre gives the leading term \(dL\). For the lower bound, the preceding construction gives a seed occupying \(s\le24\sqrt m\) of the \(m\) graph positions. Each extension to \(d\) positions produces a different row attaining the smaller-root bound. [Encoding](sparse-root-entropy/Green51SparseRootCountBounds.lean) · [Seed construction](SPARSE-ROOT-WITNESSES.md)

For the denominator, take a one-hole seed row of size \(4(s+2)\). Any row missing direction \(u\) extends to a half-size transversal of the pairs \(\{x,x+u\}\). Every intermediate superset of the seed inside this transversal still misses precisely \(u\). Thus the population has at least \(\binom{4m-4(s+2)}{k-4(s+2)}\) rows for all sufficiently large indices. This argument also applies below the critical window. [Transversal completion](sparse-root-entropy/Green51OneHoleExtensions.lean) · [Extension count](sparse-root-entropy/Green51OneHoleExtensionCounts.lean) · [Joint finite bounds](sparse-root-entropy/Green51SparseEntropyIntervals.lean)

The underlying primitive-root construction follows Abboud, Fischer, Safier and Wallheimer, Lemma 3.4. The fixed-size Poisson window for the missing directions themselves and the dense conditional count are treated separately. [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3) · [Dense root counts](DENSE-ROOT-COUNTS.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51CriticalRootOrbitScarcity` in the pinned Formal Conjectures Lake environment.
