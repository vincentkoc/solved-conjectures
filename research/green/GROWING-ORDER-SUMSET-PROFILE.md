# The expansion profile of a random covering complement

Let \(G\) be a finite abelian group, \(N=|G|\), \(k=\lfloor\sqrt N\rfloor\), and \(A\) a uniformly chosen \(k\)-subset. Write \(m_r(A)\) for the minimum of \(|T+S_1+\cdots+S_r|\) over **all** complements \(A+T=G\) and all lists with \(|S_i|\ge k\). The sets in the list may differ and every choice may depend on \(A\). At order zero the sum is \(T\). The finite minimum is attained for nonempty samples. [Definition and attainment](Green39ListExpansionMinimum.lean).

If \(r=r(k)\to\infty\) and \(r=o(\log k)\), then
\[
   \frac{m_r(A)}{k\log k}\ \xrightarrow{\ \mathbb P\ }\ 1
\]
uniformly over finite abelian groups on the critical slice. For primes the entire profile is determined up to additive \(o_{\mathbb P}(k\log k)\). For every \(r_0(k)\to\infty\),
\[
 \sup_{r\ge r_0(k)}
 \frac{|m_r(A)-\min\{p,\,k\log k+r(k-1)\}|}{k\log k}
 \ \xrightarrow{\ \mathbb P\ }\ 0 .
\]
The Lean prime statement tests whether **some** \(r\ge r_0(k)\) deviates by a given positive multiple of \(k\log k\). It uses the original filter on primes \(p\) and \(k=\lfloor\sqrt p\rfloor\). [All-group coefficient](Green39SlowOrderCoefficient.lean) · [Prime profile](Green39GrowingPrimeProfile.lean).

## Fixed-order estimate

For every fixed integer \(h\ge1\) and \(0<d<h/(h+1)\), the exceptional probability \(\Pr(m_h(A)\le d k\log k)\) is at most \(2/k\) for sufficiently large \(k\), uniformly in \(G\). The threshold for sufficiently large \(k\) may depend on \(h,d\). This improves the family of lower coefficients as the number of tests increases. The sharp leading coefficient at a particular fixed order is undetermined. [Finite compression](Green39ManySetCoverCompression.lean) · [Fixed-order bound](Green39FixedOrderExpansion.lean).

For a putative small sumset use the preceding Ruzsa–Chang covering argument to bound all coordinate fibres. Put \(D=8(h+1)\), \(t=k^{1/D}\), \(s=\lceil t^8\rceil\), and \(M=2\lceil t^3\rceil\). Choose \(s\) entries in each test set, starting with the last coordinate. The union of fibres in a remaining coordinate has at most \(s^{h-1}M\) points. Its expected intersection with the next selection is at most \(s^hM/k=O_h(t^{-5})\). One constant \(H=4D(h+2)+1\) controls every simultaneous test in every coordinate. The resulting grid has \(s^h\) points and maximum multiplicity \(H^h\). One list of \(O_h(s\log^2 k)\) centres hits every required grid image. [Recursive thinning](Green39ArbitraryTestGrid.lean) · [Hitting cost](Green39ManyImageCosts.lean).

The resulting catalogue has log cardinality \(O_h(k^{1/(h+1)}\log^3 k)\). For \(d<a<h/(h+1)\) this is absorbed by the fixed-template probability bound with negative exponent of order \(k^{1-a}/\log k\). The exponents explain the restriction on \(d\). The proof reuses Ruzsa's covering argument, the Plünnecke–Ruzsa inequality and the fixed-template estimate based on Newman's inequality. [Previous two-test proof and sources](THREE-SET-COVER-EXPANSION.md) · [Catalogue count](Green39ManySetCoverCatalogue.lean) · [Entropy comparison](Green39ManyListEntropy.lean).

## Growth and saturation

The lower event at any fixed \(h\) propagates to greater orders by monotonicity. A single prescribed pair of sets from the preceding construction gives a matching upper bound at every slowly growing order. On primes Cauchy–Davenport adds \(k-1\) per additional test until saturation. The same probability event gives, for all \(r\ge h\),
\[
 \min\{p,(1-\varepsilon)k\log k+r(k-1)\}\ \le m_r(A)\le\
 \min\{p,(1+\varepsilon)k\log k+r(k-1)\}.
\]
Here \(h\) can be fixed before \(k\) for each positive accuracy and confidence. In particular, for \(k\ge2\) the least order where **every** feasible sum is the full prime group lies strictly after each \(r\ge h\) whose upper expression before clipping is below \(p\), and at or before each \(r\ge h\) whose lower expression reaches \(p\). [Cauchy–Davenport iteration](Green39TestListGrowth.lean) · [Simultaneous inequalities](Green39SimultaneousOrderProfile.lean) · [First full order](Green39PrimeSaturationWindow.lean).

The source asks whether a cover with at most \(100k\) centres exists with probability tending to one on primes. Intersecting that exact event with the typical growing-order profile changes its probability by a quantity tending to zero. The existence of such a \(100k\)-centre cover remains open. [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean) · [Source equivalence](Green39PrimeProfileSource.lean).

## Verification and prior work

Lean 4.33.1 independently replayed 21 new modules and checked 47 named axiom reports. Another 84 modules and 147 reports qualified under the dependency-closed receipt from [the preceding two-test result](https://github.com/vincentkoc/solved-conjectures/blob/main/research/green/THREE-SET-COVER-EXPANSION.md). Eleven fresh named reports accompanied comparison with the exact pinned declaration. The audit matched 282 upstream sources and 1,405 object components. All reported axioms were among `propext`, `Classical.choice` and `Quot.sound`.

For the release source, the final independent run replayed 8 affected modules and audited 17 declarations. It reused 97 dependency-closed kernels and 177 named reports. The development and independent objects gave the same 48 named reports in the full comparison with the pinned declaration.

Exact finite calculations checked 485 samples at the primes through 13, 43,896 prefix and order comparisons, 130,065 fixed-template growth inequalities and 6,224 aligned upper bounds. An independent backwards recursion calculated saturation thresholds on affine classes in orders 5, 7, 11 and 13. At order 11, 55 samples first filled at four tests and 110 first filled at three.

Live duplicate checks covered DeepMind, Open Math Agents and the personal notebook, plus 27,929 Left to Solve records. The sole Green 39 inventory entry was Burntgogi's one-percent variant. The matching personal PRs give a single-test bound and a fixed-centre threshold. The open OMA reduction and first hypothesis address covering cost. [Single test](https://github.com/vincentkoc/solved-conjectures/pull/921) · [fixed centres](https://github.com/vincentkoc/solved-conjectures/pull/938) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/pull/116387) · [first hypothesis](https://github.com/lefttosolve2/open-math-agents/pull/133862). The profile here permits a growing number of distinct unrestricted tests. Codex assisted with the formalization. [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [One-percent variant](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Replay instructions](../README.md#replay).
