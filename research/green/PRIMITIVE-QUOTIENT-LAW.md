# Primitive differences in cyclic quotients

Let \(D+D=G\) be an ordinary two-basis in a finite abelian group, let \(k=|D|\), and choose a nonnegative integer \(B\) with \(k^2+2k\le 2|G|+B\). In a coset \(c+H\) put \(A=\{h:c+h\in D\}\), \(a=|A|\), \(N=|H|\). Choose any surjection \(\pi:H\to\mathbb Z/M\), \(M>1\). Write \(U\) for the number of ordered pairs in \(A^2\) whose difference maps to a unit, \(\phi=\varphi(M)\), and \(r=\omega(M)\) for the number of distinct prime divisors. The finite bounds are
\[
 -2^r\phi B\ \le\ 2MU-2\phi a^2\ \le\ (2^r-2)\phi B.
\]
The count retains every pair in the original coset, including the multiplicities introduced by projection. [Finite interval](Green33CosetPrimitiveCounts.lean) · [Signed character inequality](Green33SignedDifferenceInterval.lean)

For growing cyclic orders \(q\) and full bases with \(k/\sqrt q\to\sqrt2\), take cosets of any fixed index \(d\), so \(N=q/d\). For every fixed \(R\), simultaneously over all surjections with \(\omega(M)\le R\),
\[
 \frac{MU}{N\varphi(M)}\longrightarrow\frac2d.
\]
The coset, coordinate embedding, modulus, and quotient map may change at every index. In the whole cyclic coordinate group this gives \(U/\varphi(N)\to2/d\) if \(2^{\omega(N)}B/q\to0\). There is also a version uniform across **every** cyclic quotient: it suffices that \(B^{j+1}/N^j\to0\) for some fixed natural \(j\), with \(B=\max(0,k^2+2k-2q)\). In particular any fixed power saving \(B=O(q^{1-\delta})\) works by choosing \(j+1>1/\delta\). [Critical coset mass](Green33CriticalCosetMass.lean) · [Rate-sensitive law](Green33PrimitiveCosetLaw.lean) · [Bounded-prime uniformity](Green33UniformPrimitiveQuotients.lean) · [All cyclic quotients](Green33AllPrimitiveProjections.lean)

## Why the finite bounds hold

The full-basis Fourier estimate bounds every nontrivial character sum of \(D\) by \(\sqrt B\). To restrict to a coset, average the global character sums over the characters extending the chosen character of \(H\). Every extension of a nontrivial character is nontrivial. For the trivial character, separating the global trivial term gives \(\big||G|a-Nk\big|\le(|G|-N)\sqrt B\). Along a critical sequence this gives \(a^2/N\to2/d\). [Full-basis estimate](Green33FourierStability.lean) · [Character restriction to a coset](Green33CosetCharacterTransfer.lean)

The unitary Cayley graph on \(\mathbb Z/M\) has energy \(2^r\varphi(M)\). Ramaswamy and Veena give the formula, and Sury gives a proof using Ramanujan sums. The Lean argument multiplies the signed character expansions of the nonzero indicators modulo the primes dividing \(M\). This gives total absolute Fourier weight at most \(C=2^r\phi/M\) and trivial mass \(\phi/M\). The diagonal entry is zero, so the weights sum to zero. Their positive and negative sums each have magnitude at most \(C/2\). Removing the trivial mass from the positive sum gives the two different endpoints above. For unrestricted \(M\), the elementary bound \(b^{\omega(M)}\le b^bM\), applied with \(b=2^{j+1}\), absorbs the number of prime divisors into the power saving. [Ramaswamy and Veena, Theorems 3.1 and 3.7](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v16i1n24) · [Sury’s comment](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1n24/comment/) · [Character products](Green33CharacterExpansions.lean) · [Cyclic spectrum](Green33PrimitiveSpectrum.lean) · [Prime-count bound](Green33PrimeFactorSieveCost.lean)

## Even-order obstructions

For a full basis of \(\mathbb Z/(2v)\), write \(A_0,A_1\subseteq\mathbb Z/v\) for the two parity layers. If every mixed sum in the inner group has a unique representation, Sands’s divisor exclusion gives one layer with no unit difference. At every \(v>1\) this forces
\[
 2\min(|A_0|,|A_1|)^2 \ \le\ 2^{\omega(v)} B.
\]
On a critical sequence of direct mixed tilings, \(\omega(v)\to\infty\). More strongly, for every \(j\ge0\) a direct tiling forces \(v^j\le9^{j+1}(2^{j+1})^{2^{j+1}} B^{j+1}\). Thus a power saving forces two **distinct even-odd pairs** with the same sum at every sufficiently late index, for arbitrary factorizations of \(v\). The proof applies to asymmetric layers and to unbounded additive deficits. The earlier imbalance estimate requires reflection of both layers. [Sands’s exclusion, Łaba and Londner, Theorem 2.5](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/combinatorial-and-harmonicanalytic-methods-for-integer-tilings/21F92E36210451C3039EA5CC6D1883E8) · [Direct tiling cost](Green33DirectPrimitiveObstruction.lean) · [Finite power gap and literal repeated pairs](Green33PrimitivePowerGap.lean) · [Reflected layers](EVEN-ORDER-MIXED-SURPLUS.md)

If a parity layer has no primitive pair in some prime-power quotient, then \(18v\le 4k^2+9k\). Consequently \(k/\sqrt{2v}\) has limiting coefficient at least \(3/2\) whenever that ratio converges and \(v\to\infty\). In particular this applies when one parity layer is confined to a single class modulo any prime dividing \(v\); both choices may vary. The notebook’s three-residue-class argument already gives the same limiting coefficient and a sharper finite bound for the missing-class-modulo-four case. [Quotient gap](Green33PrimitiveQuotientGap.lean) · [Three residue classes](THREE-RESIDUE-CLASSES.md)

## Verification and scope

Direct enumeration for \(2\le q\le17\) checked every full basis containing zero with at most seven labels, totalling 11,768 bases. All 123,936 coset-and-quotient tests passed, including 38,057 proper projections and 1,928 applicable prime-power gap tests. Separately, Ramanujan sums give the stated graph energy at every modulus from 2 through 150. The pinned declaration uses the original ordinary sumset and normalization. These are necessary conditions on its witnesses. Existence at the Green constant remains open. The independent Lean 4.33.1 replay starts at **Green33PrimitivePowerGap**, covering 33 notebook modules with 36 printed theorem reports in the 12 new files. Codex assisted with the formalization. [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/33.lean#L43-L49) · [Replay](../README.md#replay) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1589) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/3613)
