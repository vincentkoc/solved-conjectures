# Factorial entropy after revealing the index class

Let \(I=[b,b+h)\) consist of nonnegative integers below a prime \(p\). For \(m\ge1\), put \(R=h/m\). In each nonempty class \(z\bmod m\), choose \(n\) uniformly from the indices in \(I\) in that class. Write \(H_z\) for the Shannon entropy of \(n!\bmod p\) in natural units. The conditional entropy \(H_I(F\mid n\bmod m)\) averages \(H_z\) with weights equal to the class sizes divided by \(h\).

For every real \(\beta<6/11\), a threshold depending only on \(\beta\) gives both conclusions whenever \(R\) exceeds it.

* \(H_I(F\mid n\bmod m)>\beta\log R\).
* Every three consecutive cyclic classes contain a \(z\) with \(H_z>\beta\log R\), including triples crossing zero. At least \(\lceil m/3\rceil\) classes therefore have this entropy and each of them contains more than \(R^\beta\) distinct factorial residues.

Both conclusions allow \(m\) to grow. At \(b=1,\ h=p-1\) they use exactly the positive indices and the modular reduction in the host declaration. The host asks whether the fraction of distinct residues tends to \(1-1/e\) along the primes. That limit remains open. [Uniform and canonical entropy](Erdos478UniformPhaseEntropy.lean.in) · [Every three classes](Erdos478EveryThreePhaseEntropies.lean.in) · [Canonical progression images](Erdos478CanonicalProgressionImages.lean.in) · [Pinned host declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## The weighted estimate

Give the start \(U\) any finite probability law on indices with \(U+2<p\). Given any finite side information \(Z\), set \(d=H(U\mid Z)\) and \(H_j=H((U+j)!\bmod p\mid Z)\). Then
\[
6d\le 3H_0+4H_1+4H_2+\log 1331+29+18\log(2+d).
\]
The formal theorem takes a probability law for \(Z\) and a conditional law of \(U\) at each occupied \(z\). The conditional laws may overlap and may have arbitrary real atom weights. This includes randomized observations. Zero-weight atoms are omitted. [Weighted factorial theorem](Erdos478ConditionalFactorialInformation.lean.in) · [Conditioning](Erdos478ConditioningBoxEntropy.lean)

For one law, divide each factorial observable into bins indexed by \(k=\lfloor-\log q_y\rfloor\), where \(q_y\) is the observed mass. Bin \(k\) has at most \(e^{k+1}\) labels. Partition starts by the three bin indices. If a cell has \(t\) starts and its three alphabets have sizes \(a,b,c\), the previously checked factorial estimate gives \(t^6\le1331\,a^3b^4c^4\). Assign each start in that cell reference mass \((1-r)^3r^{k_0+k_1+k_2}/t\). The total reference mass is at most one. Gibbs' inequality, followed by \(r=(1+H(U))/(2+H(U))\), controls the cost of specifying the bins in terms of the source entropy. Averaging the bound over \(Z\) uses concavity of the logarithm. [Box estimate](Erdos478FactorialBoxCounts.lean.in) · [Probability bins](Erdos478ProbabilityLevelSizes.lean) · [Geometric mass](Erdos478WeightedCellCoding.lean) · [Entropy from boxes](Erdos478EntropyFromWeightedBoxes.lean)

## From starts to full classes

Take starts in \([b,b+h-2)\). Revealing \(n\bmod m\) costs at most \(\log m\) units of source entropy. Shifting starts by \(j=0,1,2\) preserves equality of the observed classes. For nested finite samples, the sample size times the output entropy is monotone under inclusion. This follows by comparing the smaller sample with the output distribution on the larger sample using cross entropy. Applying this within each class accounts for the two endpoints. In particular, with \(h\ge4\), \(L=\log R\) and \(L\ge1+\log2\),
\[
6L\le 11H_I(F\mid n\bmod m)+\log1331+73+6\log2+18\log(2+L).
\]
[Sample comparison](Erdos478UniformInformationMonotonicity.lean) · [Boundary estimate](Erdos478IntervalPhaseCore.lean.in) · [Finite inequality](Erdos478UniformPhaseEntropy.lean.in)

For the local statement fix \(0\le a<m\) and \(k=\lfloor(h-2)/m\rfloor\). The \(k\) starts \(b+a+im\), \(0\le i<k\), fit simultaneously in the three classes \(z_j=(b+a+j)\bmod m\) after shifts \(j=0,1,2\). Each shifted sample misses at most four points of its full class. For \(k\ge4\), comparison with the full classes gives
\[
6\log k\le3H_{z_0}+4H_{z_1}+4H_{z_2}+\log1331+117+18\log(2+\log k).
\]
A high-entropy class can cover at most three offsets, even for \(m=1,2\). At \(p=100003,\ b=1,\ h=p-1,\ m=99\), the 99 classes contain 1,010 or 1,011 indices each. Their smallest measured entropy is about 6.904 nats. [Progression and class estimates](Erdos478PhaseProgressionSamples.lean) · [Local inequality](Erdos478AdjacentPhaseCore.lean.in) · [Cyclic counting](Erdos478CyclicPhaseCover.lean)

## Attribution and replay

The three-alphabet estimate uses Hu's factorial transition and multiplicity argument and Lewko's incidence theorem. The earlier notebook result bounds the entropy of a uniform consecutive sample. The present proof handles arbitrary weighted starts and side information, including the distribution of multiplicities within individual classes of a growing modulus. The image-size corollary alone can also be obtained by applying the earlier box estimate directly to a progression of starts. Garaev, Luca and Shparlinski study diagonal congruences and factorial exponential sums. Historical priority for the conditional entropy bounds is unestablished. [Hu](https://arxiv.org/abs/2608.01781) · [Hu's Lean source](https://github.com/hxypqr/factorial-residues-mod-prime/tree/48bd9059408858b01097e3cf43774193d3151298) · [Lewko's Lean source](https://github.com/mrklwk/szemeredi-trotter-lean/tree/844228bc6c042e59373888d1b69f4e215d1c00e4) · [Earlier notebook entropy theorem](FactorialResidueEntropy.md) · [Garaev, Luca and Shparlinski](https://arxiv.org/abs/math/0403424)

The live DeepMind issue and formalization PR concern the host problem. The two matching Open Math Agents PRs give a reduction and a complement bridge. The Left to Solve solved index and these repository searches were checked on 29 November 2026. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Formalization PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement bridge](https://github.com/lefttosolve2/open-math-agents/pull/73610)

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following. The replay checks the pinned external sources and their compatibility edits. Local archives can be supplied with `--hu-archive` and `--lewko-archive`.

```sh
lake env python3 "$NOTEBOOK/research/erdos/478/replay-transition-incidences" --with-phase-entropy
```
