# Random restrictions of the factorial indices

Use the positive interval \(V=\{1,\ldots,p-1\}\). In a retained set \(J\subseteq V\), the factorial-image deficit is \(|J|-|\{j!\bmod p:j\in J\}|\). Choose \(0<A<1/200\). For all sufficiently large \(K\), then every finite modulus bound \(M\), and all sufficiently large \(X=X(A,K,M)\), the following holds in **every reduced class** \(a\bmod m\), \(1\le m\le M\). More than a \(1-\exp(-AK/\log K)\) fraction of primes \(p\le X\) in that class have the following property simultaneously for every sample size \(h\) with \((p-1)/2\le h\le p-1\). Choose a uniform \(h\)-subset \(J\) of the positive factorial indices. With probability at least
\[
1-2\exp\!\left(-\frac{K}{720\log K}\right),
\qquad |J|-|\{j!\bmod p:j\in J\}|\ \ge\ \left\lfloor\frac{K}{5\log K}\right\rfloor .
\]
The outer denominator counts the primes through \(X\) in the class. The inner denominator is \(\binom{p-1}{h}\). The lower bound on success applies separately to each sample size at the same prime. [Two-level theorem](Erdos478NaturalIndexRestrictions.lean.in) · [Fixed-size sample measure](Erdos478RetainedFactorialLayers.lean) · [Earlier full-interval estimate](ReducedClassFactorialDeficits.md)

More generally take \(0\le 4b<c<1\) with \(c>0\). Use threshold \(\lfloor bK/\log K\rfloor\). Any \(0<A<(1-c)^2/2\) works for the outer exception. The inner exception is at most \(2\exp(-(1-4b/c)^2cK/(8\log K))\). Thus every fixed coefficient \(b<1/4\) with \(b\ge0\) is available. The full Erdős 478 limit of the image size divided by \(p\) remains open. [Gaussian sample bound](Erdos478GaussianRestrictionTails.lean) · [Arithmetic transfer](Erdos478RestrictionBandTransfer.lean.in) · [Pinned host interval](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Counting restrictions at one prime

Take any set of positive gap lengths at most \(H\). Draw an edge between \(i<j\) in \(V\) when \(j-i\) is a selected length and \(i!\equiv j!\pmod p\). If \(p>(2H+2)^{H^2}\), these edges form a matching. Two edges meeting at an index would lie in a span of at most \(2H\), contradicting the earlier translated-resultant bound with the two actual gaps as exponents. Write \(d\) for the number of edges, \(N=p-1\), and \(S(J)\) for the number whose two ends belong to \(J\). Each intact edge gives a distinct repeated upper index, so \(S(J)\) is a lower bound for the actual restricted deficit. [Explicit matching cutoff](Erdos478ShortCollisionMatchings.lean) · [Canonical edges and repetitions](Erdos478RetainedCollisionEdges.lean) · [Earlier separation theorem](SeparatedFactorialCollisions.md)

The exact marked subset polynomial is
\[
\sum_{J\subseteq V}u^{|J|}v^{N-|J|}z^{S(J)}
=(u+v)^{N-2d}(v^2+2uv+zu^2)^d .
\]
Thus independent index retention with probability \(\theta\) makes \(S(J)\) exactly binomial with \(d\) trials and success probability \(\theta^2\). Under uniform sampling **without replacement** at size \(h\le N\), the exact binomial moments are
\[
\sum_{|J|=h}\binom{S(J)}r=\binom dr\binom{N-2r}{N-h}
\quad (0\le r\le d).
\]
The polynomial also counts individual fixed-size outcomes by its coefficients. Both identities count retained pairs of actual factorial indices. The law of the full deficit may include other repetitions. [Retention polynomial](Erdos478MatchingRetentionPolynomial.lean) · [Fixed-size factorial moments](Erdos478FixedSizeFactorialMoments.lean)

The failure of a prescribed deficit is hereditary under taking subsets. Double-counting nested subsets shows that its fraction on the layer of size \(h\ge N/2\) is at most twice its probability under independent half-retention. This is the classical local LYM argument. Applying the binomial exponential moment and using the earlier reduced-class estimate for the certified prime gap lengths in \((K,2K]\) gives the displayed bounds. The finite matching and binomial counting principles are classical. Historical priority for this factorial-restriction application is unestablished. [Layer double count](Erdos478RestrictionLayers.lean) · [Half-layer comparison](Erdos478HalfSizeRestrictionBounds.lean) · [Digit-certified lengths](DensityOnePrimeGapLengths.md) · [Earlier deletion of whole lengths](TrimmedCollisionBands.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750)

## Replay

From the pinned Formal Conjectures Lake environment run the supplemental target.

```bash
lake env python3 "$notebook/research/erdos/478/replay-natural-density" --target random-index-restrictions
```

The independent replay covered 452 modules, 751 import edges and 275 pinned external modules. Each of the 14 new strict objects matched development byte for byte. The generated audit checked all 51 new declarations, 15 prerequisites and 15 typed scope comparisons. The new declarations use only `propext`, `Classical.choice` and `Quot.sound`. The separately compared upstream limit retains its existing `sorryAx`. [Replay script](replay-natural-density) · [Pinned analytic port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a)
