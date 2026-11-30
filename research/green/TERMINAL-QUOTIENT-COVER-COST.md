# The terminal cost of an expanding translate cover

Let \(A\) be a nonempty subset of a finite abelian group \(G\) of order \(N\), and let \(1\le k\le N\). Write \(m_r(A)\) for the minimum of \(|T+S_1+\cdots+S_r|\) over covers \(A+T=G\) and arbitrary sets \(|S_i|\ge k\). All choices may depend on \(A\). For \(r=0\) only \(T\) contributes. For any nonempty \(C\) in any finite abelian group, \(\tau(C)\) denotes its least number of covering translates.

## Exact terminal value

The sequence \(m_r(A)\) eventually equals
\[
  t(A)=\min_{\substack{H\le G\\ |H|\ge k}} |H|\,\tau(\pi_H A),
\]
where \(\pi_H:G\to G/H\) is the quotient map. In fact
\[
  \min\{t(A),m_0(A)+r\lceil k/2\rceil\}\le m_r(A)\le t(A).
\]
Consequently, equality with \(t(A)\) holds as soon as \(r\lceil k/2\rceil\ge t(A)-m_0(A)\). [Quotient minimum](Green39TerminalQuotientCost.lean) · [growth and stabilization](Green39FastTerminalCover.lean).

A cover stabilized by \(H\) is the full preimage of a quotient cover and can absorb arbitrarily many additions of \(H\). Conversely, for a partial sum \(B\) and its next test \(S\), let \(H=\operatorname{Stab}(B+S)\). Kneser's theorem gives \(|B+S|-|B|\ge |S+H|-|H|\). When \(h=|H|<k\), the positive multiple \(|S+H|\) is at least \(k\) and at least \(2h\), so the increment is at least \(\lceil k/2\rceil\). When \(h\ge k\), the new sum is itself an eligible periodic cover. The proof allows every integer increment \(\delta\) satisfying \(\delta\le h(\lceil k/h\rceil-1)\) for all divisors \(h\mid N\) with \(1\le h<k\). [Finite step](Green39PreterminalGrowth.lean) · [Kneser's theorem, DeVos](https://arxiv.org/abs/1303.3539).

## Arithmetic window for random samples

Choose \(A\) uniformly among all \(k=\lfloor\sqrt N\rfloor\) element subsets. For \(0\le L\le N\), write \(D_{N,k}(L)\) for the least \(m\in[L,N]\) divisible by some divisor \(d\mid N\) with \(d\ge k\). For each fixed \(0<\varepsilon<1\), uniformly in all such groups for sufficiently large \(k\),
\[
 D_{N,k}(\lceil(1-\varepsilon)k\log k\rceil)\ \le\ t(A)\ \le\
 D_{N,k}(\lceil(1+\varepsilon)k\log k\rceil)
\]
except on an event of probability at most \(2/k+4k^{-\varepsilon/2}\). If both rounded endpoints agree, this gives the exact terminal value with that probability guarantee. [Arithmetic window](Green39TerminalArithmeticWindow.lean) · [exact values across a gap](Green39ExactPeriodicCost.lean).

For the lower bound, the fixed-order random expansion estimate places \(t(A)\) above \((1-\varepsilon)k\log k\), and the size of any periodic cover is a multiple of its period-group order. For the upper bound, each divisor \(d\mid N\) occurs as a subgroup order. Fix a union \(T\) of \(D_{N,k}(L)/d\) cosets for a divisor realizing the upper endpoint. Only \(N/d\) quotient representatives need coverage, so the uniform-slice failure probability is at most \((N/d)\exp(-k|T|/N)\). [Fixed-order lower bound](Green39FixedOrderExpansion.lean) · [subgroups of prescribed order](Green39CriticalDivisors.lean) · [coset estimate](Green39FixedCosetCoverage.lean).

If \(N=k^2\), every cutoff \(r_0(k)\to\infty\) gives
\[
  \sup_{r\ge r_0(k)}\left|\frac{m_r(A)}{k\log k}-1\right|\xrightarrow{\mathbb P}0
\]
uniformly over abelian groups of that order. The same argument applies to critical groups admitting \(H\) with \(k\le |H|=o(k\log k)\). For prime \(N=p\), the terminal value equals \(p\) whenever \(2\le k\le p\). The literal source measures the order-zero event \(m_0(A)\le100k\) on the prime slice. Its limiting probability remains open. [Square-order law](Green39AllSquareOrders.lean) · [exact prime comparison](Green39TerminalSourceScope.lean) · [pinned Green 39](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/39.lean).

## Evidence and attribution

On \(\mathbb Z/12\mathbb Z\), \(A=\{0,1,2\}\), \(k=3\), the quotient costs at subgroup orders \(3,4,6,12\) are \(6,4,6,12\). The minimum uses the subgroup of order four. Exhaustive finite checks across 13 small cyclic and noncyclic groups compared 1,025 samples, 3,995 quotient optima and 11,789 order bounds. Separate checks covered 114 integer ceilings, 119 periodic templates and 27,276 sample–template pairs.

The Kneser module retains the Apache 2.0 notices and license of Mantas Bakšys and Yaël Dillies and the pinned adaptation by Jenil Bodhani. The covering-number notation follows the translate-cover literature. The inherited random lower bound and its proof inputs are documented in the preceding notebook result. [Original Lean sources](https://github.com/gdahia/ExtendingPollardForTRepresentableSums/tree/516693eeee1f4e3a123b0cd7f1b8c75e85fc6d10/ExtendingPollardForTRepresentableSums/Kneser) · [Bodhani's adaptation](https://github.com/lefttosolve2/open-math-agents/pull/1097) · [Bollobás–Janson–Riordan](https://arxiv.org/abs/0910.3815) · [growing-order expansion](GROWING-ORDER-SUMSET-PROFILE.md).

Lean 4.33.1 independently replayed 16 new modules and checked 40 named axiom reports. Another 103 modules and 190 reports qualified under the dependency-closed receipt from [the preceding growing-order result](https://github.com/vincentkoc/solved-conjectures/blob/main/research/green/GROWING-ORDER-SUMSET-PROFILE.md). Eleven fresh named reports accompanied comparison with the exact pinned declaration. The audit matched 282 upstream sources and 1,405 object components. All reported axioms were among `propext`, `Classical.choice` and `Quot.sound`.

For the release source, the final independent run replayed 5 affected modules and audited 10 declarations. It reused 114 dependency-closed kernels and 220 named reports. The development and independent objects gave the same 40 named reports in the full comparison with the pinned declaration.

The release search covered DeepMind, Open Math Agents, the personal notebook and 28,000 Left to Solve records. Left to Solve listed the one-percent variant. The two broad search hits concerned cyclic Steiner triples and an Erdős–Gyárfás problem. This is a personal notebook contribution. [DeepMind discussion](https://github.com/google-deepmind/formal-conjectures/issues/1595) · [one-percent variant](https://github.com/lefttosolve2/open-math-agents/pull/13768) · [Steiner triples](https://github.com/lefttosolve2/open-math-agents/pull/70610) · [Erdős–Gyárfás](https://github.com/lefttosolve2/open-math-agents/pull/23343).
