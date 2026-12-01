# Lower tails for the sampled factorial-image deficit

Take a prime \(p\) and choose a uniform \(h\)-subset \(J\) of the \(N=p-1\) indices \(1,\ldots,p-1\), with \(1\le h\le N\). Write \(D(J)=|J|-|\{j!\bmod p:j\in J\}|\) and let \(V_p\) be the number of **ordered pairs of different indices** with equal factorial residues. For \(V_p>0\) put \(t=h\sqrt{V_p}/N\). For every \(0<c<1\),
\[
\Pr[D(J)\le ct]\ \le\ {\rm e}(1+t)^2\exp[-(1-c+c\log c)t].
\]
The sampling denominator is \(\binom{N}{h}\). For each \(0<B<1-c+c\log c\) there is a threshold depending only on \(B,c\) above which the right-hand side can be replaced by \(\exp(-Bt)\). These bounds hold for every feasible sample size and every prime with positive pair count. They also hold for arbitrary finite labelled populations when \(V\) counts their ordered equal-label pairs. [Finite inequality](Erdos478IntrinsicRepeatRate.lean) · [Factorial interval and deletion event](Erdos478FactorialDeletionRate.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

The event \(D(J)\le r\) says exactly that after seeing \(J\) one can delete at most \(r\) indices and leave an injective factorial map. It also equals the event that *some* extension \(J\subseteq U\subseteq[1,p)\) can be made injective with that deletion budget. On a successful sample, every extension withstands the chosen number of deletions. [Representatives in every fiber](Erdos478RepairableFactorialSamples.lean) · [Arbitrary extensions](Erdos478AdaptiveExtensionDeficits.lean)

## A shrinking sampling fraction in reduced prime classes

Choose \(0<A<1/200,\ 0<c<1,\ 0<B<1-c+c\log c\). Put
\[
L_K=2\lceil 0.9K/\log K\rceil,\qquad g_K=L_K^{1/4}.
\]
For every sufficiently large \(K\), then every finite modulus bound \(M\), then all sufficiently large \(X=X(K,M)\), the following holds in every reduced class \(a\bmod m\), \(1\le m\le M\). More than a \(1-\exp(-AK/\log K)\) fraction of the primes \(p\le X\) in that class have \(V_p\ge L_K\) and satisfy the following sample bound. Take any \(h\) from \(\lceil N/g_K\rceil\) to \(N\). The probability that some extension of the sampled indices admits an injective remainder after at most \(\lfloor c g_K\rfloor\) deletions is at most \(\exp(-B g_K)\). In particular one may start with \(\lceil N/g_K\rceil<N/g_K+1\) sampled indices. The sample fraction \(1/g_K\) tends to zero, while the deletion budget grows. The denominator for the outside exception is the number of primes in the specified class up to \(X\). [Simultaneous class theorem](Erdos478AdaptiveSparseDeletionLaw.lean.in) · [Pair-count floor and shrinking threshold](Erdos478ShrinkingResilientSamples.lean.in)

## Two thinnings

Independently retain members of a finite population with probability \(x\). Thin that selection again with probability \(y\). The resulting subset has retention probability \(xy\). Given an intermediate set \(J\), keep one representative of each occupied fiber. If the second thinning avoids all \(D(J)\) additional indices, its output is injective. This gives \(\mathbb E[(1-y)^{D(J)}]\le\Pr[\text{the twice-thinned set is injective}]\). The pair-count bound for the latter probability is \((1+xy\sqrt V)e^{-xy\sqrt V}\). [Exact thinning composition](Erdos478ThinnedSubsetObservables.lean) · [Generating-function inequality](Erdos478SampledDeficitTransform.lean) · [Earlier pair bound](Erdos478BernoulliPairEnergy.lean)

For fixed-size sampling, the probability of a small deficit decreases with sample size. Varying the size with a binomial law of mean \((1-e)h\) gives a multiplicative transfer cost of at most \(1/e\) by the first-moment bound. Take \(y=1-c\) and \(e=1/(1+t)\). Optimizing the exponential factor produces the displayed rate, uniformly in the fiber sizes. [Multiplicative transfer](Erdos478MultiplicativeLayerTransfer.lean) · [Optimization](Erdos478DeficitEntropyEnvelope.lean)

Schulte-Geers treats collision times for general finite maps, including sampling without replacement. Klurman and Munsch study the arithmetic problem of missing factorial residues. The arithmetic input used here is the notebook's previously checked class-relative dyadic bound. The result concerns uniform random restrictions of the canonical factorial image. The normalized full-image limit and historical priority for this sampled estimate remain open here. [Schulte-Geers](https://arxiv.org/abs/1402.5547) · [Klurman and Munsch](https://arxiv.org/abs/1505.01198) · [Class-relative arithmetic input](Erdos478NaturalReducedClassDeficits.lean.in)

## Replay

Use the notebook's supplemental natural-density runner with target `sampled-deficit-rate`. The exact pinned graph contains 491 modules and 802 direct imports, including the 275-module analytic dependency graph. Lean ran 462 fresh kernel checks and inherited 29 exact dependency-closed checks from qualified receipts. All 14 new module objects were independently built and matched their development hashes. The 15 typed fixtures and matching named axiom audits cover 43 new declarations, 17 prior declarations, and the separately compared canonical host. Only the upstream conjecture carries its placeholder axiom.
