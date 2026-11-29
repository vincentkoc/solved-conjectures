# Sparse rows attaining the smaller-root bound

Let \(H=\mathbb F_2^{n+3}\) have order \(h=8m\), where \(m=2^n\) and \(n\ge8\). For every multiple of four \(k\) satisfying
\[
1152h\le k^2,\qquad k\le h/2,
\]
there is a \(k\)-element row \(B\subseteq H\) with \(B+B=H\setminus\{u\}\) for some \(u\ne0\). In \(\mathbb F_2\times H\), the square of the set with rows \(\{0\}\) and \(B\) has roots of sizes \(k+1\) and \(k/4+4\). Their sizes distinguish their translation orbits. The latter attains the upper bound for every root outside the maximum orbit. [Existence at each size](sparse-root-seeds/Green51SparseAttainingRows.lean) · [Upper bound](ONE-HOLE-ROOT-ORBITS.md)

Write \(k=4d\). There is a single seed size \(s\) for each dimension, with \(s^2\le576m\), such that at least \(\binom{m-s}{d-s}\) distinct rows attain these sizes whenever \(s\le d\le m\) and \(d>1\). The threshold above ensures \(s\le d\). It gives examples at the critical scale \(k^2\sim2h\log h\) as well as throughout the denser slices. [Attaining rows](sparse-root-seeds/Green51AttainingRootRows.lean) · [Dimension and seed size](sparse-root-seeds/Green51AxisSeedDimensions.lean)

The construction uses \(H=W\times\mathbb F_2^3\) and the four-point set \(C=\{0,e_1,e_2,e_3\}\) in the last three coordinates. Start with a partial function on \(W\). For each nonzero displacement \(w\) and each label \(a\in\mathbb F_2^3\), the seed supplies two points \(z,z+w\) whose labels sum to \(a\). This property persists when the domain grows. Put a translate of \(C\) over each domain point, using its label as the translation. The resulting row recovers the domain by projection. The second root has the four origin points in one fibre and the partial graph in the other. [Partial graph sums](sparse-root-seeds/Green51PartialGraphSquares.lean) · [Root witnesses and projection](sparse-root-seeds/Green51PartialGraphRootWitness.lean)

To build the seed, write \(W=Z\times X\times Y\) with \(|Z|=64\) and \(|X|\le |Y|\le2|X|\). In \(X\times Y\), take \(L=X\times\{0\}\,\cup\,(X\setminus\{0\})\times\{e\}\) and \(R=\{0\}\times(Y\setminus\{0\})\), where \(e\ne0\). The sets are disjoint and \(L+R\) contains every nonzero point. Label the \(Z\)-fibres over \(L\) by zero. Over \(R\), use multiplication on \(\mathbb F_8\times\mathbb F_8\) with values in the three-dimensional binary space. Every nonzero derivative of this multiplication map is surjective. The seed has \(64(2|X|+|Y|-2)\) points. The count follows by choosing the remaining domain points freely. [Axis calculation](sparse-root-seeds/Green51CrossAxisCover.lean) · [Seed](sparse-root-seeds/Green51CompleteAxisSeeds.lean) · [Counting extensions](sparse-root-seeds/Green51SeedSupportCounts.lean)

The primitive-set terminology follows Lemma 3.4 of Abboud, Fischer, Safier and Wallheimer. The cube construction and missing-direction setting are described in the preceding notebook results. [Recognizing Sumsets is NP-Complete, §3](https://arxiv.org/html/2410.18661v1#S3) · [Dense root counts](DENSE-ROOT-COUNTS.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SparseAttainingRows` in the pinned Formal Conjectures Lake environment.
