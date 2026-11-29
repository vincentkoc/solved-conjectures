# Sparse low-entropy classes of factorial residues

Let \(p\) be prime and let \(I=[b,b+h)\) be an integer interval with \(b+h\le p\). Fix \(m\ge1\) and write \(r=h/m\), \(k=\max(0,\lfloor r\rfloor-1)\). For \(0\le a<m\), sample \(n\) uniformly from the part of \(I\) with \(n\equiv b+a\bmod m\), and let \(H_a\) be the Shannon entropy of \(n!\bmod p\) in nats. Let \(S_t=\{a:H_a\le t\}\).

For \(k\ge1\) and every real threshold \(t\), the exceptional set satisfies
\[
  k\,|S_t|\le m\exp\!\left(2(k+2)t/k\right).
\]
Moreover, if \(a,(a+\ell)\bmod m\in S_t\) and \(1\le\ell\le m\), then \(\ell\ge k\exp(-2(k+2)t/k)\). This includes the full return \(\ell=m\) to the starting class. [Finite count](Erdos478SparsePhaseCount.lean) · [Spacing and canonical images](Erdos478SmallPhaseSpacing.lean)

For \(r\ge4\) and \(\beta\ge0\),
\[
 \frac{|S_{\beta\log r}|}{m}\le
 \frac{r}{r-2}\exp\!\left(\frac{4\beta\log r}{r-2}\right) r^{2\beta-1}.
\]
The factor multiplying \(r^{2\beta-1}\) tends to one for fixed \(\beta\). In particular, for \(0\le\beta<1/2\), the exceptional proportion tends to zero uniformly in the prime, window and modulus as \(h/m\to\infty\). If the right side multiplied by \(m\) is strictly below one, every class has entropy greater than \(\beta\log r\). In particular, for fixed \(0<c<1\), this holds for all sufficiently large \(r\) whenever \(m\le c r^{1-2\beta}\). An earlier result gives a larger entropy exponent, below \(6/11\), somewhere in each three consecutive classes. [Explicit factor and limit](Erdos478PhaseTailEnvelope.lean) · [Uniform statements](Erdos478UniformSparsePhases.lean) · [Earlier three-class result](ConditionalFactorialEntropy.md)

There is also a direct integer estimate. If \(s\) classes each contain at most \(M\) distinct factorial residues, then \(sk\le mM^2\). For \(I=[1,p)\) the Lean statement uses exactly the positive indices and factorial reduction from the pinned host. The host asks for the limiting fraction of residues in the full unpartitioned image, with conjectural limit \(1-1/e\). These inequalities control the distribution among index classes and leave that limit open. [Integer image bound](Erdos478SparseFactorialImages.lean) · [Pinned host](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/478.lean)

## Proof

For \(n<p\), fixing the nonzero first factorial residue \(u\) and the last residue \(v\) at distance \(\ell>0\) specifies a polynomial equation in \(n+\ell\) over \(\mathbb F_p\). The falling factorial polynomial of degree \(\ell\) must equal \(v/u\). It has at most \(\ell\) distinct roots, even for \(\ell\ge p\), and the starting indices are distinct modulo \(p\). For an arbitrary real-weighted law \(P\) on the starts, the product of the two marginal probabilities, divided by \(\ell\), is therefore a subprobability on the starts. Gibbs' inequality gives \(H(P)\le H(n!)+H((n+\ell)!)+\log\ell\), with both factorials reduced modulo \(p\). [Polynomial fibres](Erdos478ArbitraryDistanceFibres.lean) · [Weighted entropy](Erdos478PairedObservationEntropy.lean)

Use the common starts \(b+a+im\), \(0\le i<k\). For every \(0\le\ell\le m\), translating them by \(\ell\) stays in the correct full class of the window. Each full class has at most \(k+2\) indices. The product of sample size and entropy is monotone under inclusion, so
\[
 k(\log k-\log\ell)\le (k+2)(H_a+H_{(a+\ell)\bmod m}).
\]
For a set of \(s>0\) offsets, some positive cyclic return has \(s\ell\le m\). Otherwise the arcs of length \(\lfloor m/s\rfloor+1\) starting at those offsets would be disjoint. Applying the entropy inequality to that return proves the count. For the direct image estimate, the same \(k\) starts occupy at most \(M^2\) endpoint pairs with at most \(\ell\) indices per pair. [Window comparison](Erdos478PeriodicEndpointSamples.lean) · [Two classes](Erdos478SeparatedPhaseInformation.lean) · [Cyclic return](Erdos478CyclicShortReturn.lean)

## Sources and verification

The factorial quotient and polynomial root argument are classical tools in work on factorial residues. Garaev, Luca and Shparlinski study factorial congruences and exponential sums. Grebennikov, Sagdeev, Semchankau and Vasilevskii bound the number of residues in long intervals. Hu uses factorial transition identities and incidences for a consecutive image. The earlier notebook bound uses Hu's and Lewko's arguments to control three adjacent classes. The present proof combines arbitrary-gap fibres with cyclic packing and a two-marginal entropy bound. Historical priority for the resulting phase tail is unestablished. [Garaev, Luca and Shparlinski](https://arxiv.org/abs/math/0403424) · [Grebennikov et al.](https://doi.org/10.4171/rmi/1422) · [Hu](https://arxiv.org/abs/2608.01781) · [Earlier notebook bound](ConditionalFactorialEntropy.md)

A separate enumeration over all primes through 59 checked 63,665 choices of interval and modulus with \(h/m\ge2\). It checked the entropy inequality for 4,236,572 ordered phase pairs and the count bound at 414,002 observed entropy ranks. A second enumeration included intervals with \(1\le h/m<2\) and checked the quadratic image estimate at 245,367 observed caps. For 29,768 caps exactly one class was small. At \(p=65537\) and \(m=8\) on the full positive interval, the integer bound certifies at least 32 distinct residues in every class and at most four classes with 64 or fewer. Direct enumeration found between 7,666 and 7,711 distinct residues in each class.

The DeepMind issue and formalization PR concern the host statement. The two Open Math Agents PRs address a reduction and a complement bridge. The Left to Solve solved index contained no matching 478 declaration on 29 November 2026. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/750) · [Host PR](https://github.com/google-deepmind/formal-conjectures/pull/4078) · [Left to Solve](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/73139) · [OMA complement bridge](https://github.com/lefttosolve2/open-math-agents/pull/73610)

An independent build from 19 isolated notebook sources replayed every compiled module through the Lean kernel. All ten new compiled objects matched the development build byte for byte. The canonical 478 module was independently built from the pinned host source and replayed. The 26 new declarations and five imported declarations audited use only standard Lean axioms. The separately printed host declaration retains its existing placeholder. Nine scope examples checked the finite and asymptotic bounds against the host interval, including a singleton cyclic return. Two further comparisons identified the entropy and the image with the earlier notebook definitions by definitional equality.

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos478SmallPhaseSpacing
```
