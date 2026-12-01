# Prime divisors of Lucas–Fibonacci terms at sums of two squares

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). An explicitly defined set of observation primes has relative natural density strictly between \(29/1000\) and \(3/100\). Every prime in that set fails to divide \(U_{x^2+y^2}\) for every \(x,y\ge0\). The denominator is \(\pi(X)\), the number of all primes through \(X\). The result is unconditional. The density of the full set of prime divisors at these indices and the infinitude of prime sequence values remain open. [Density theorem](HosoyaInertGapGlobalDensity.lean.in) · [Enclosure](HosoyaInertGapEnclosure.lean) · [Pinned prime-value predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For \(p>11\), let \(M=p-(5/p)\) be the size of the Fibonacci torus, \(z\) the Fibonacci rank of apparition and \(T\) the order of the trace-\(27/11\) target in that torus. Set \(I=M/z\) and \(J=M/T\). Count \(p\) if some prime \(\ell\equiv3\bmod4\) has
\[
 h=v_\ell(I),\qquad k=v_\ell(J),\qquad k-h>0\text{ odd},\qquad \ell^{k+1}\mid M.
\]
The density of this set is
\[
 1-\prod_{\ell\equiv3\bmod4}
 \left(1-\frac{(\ell-1)\ell^3}{(\ell^3-1)(\ell^4-1)}\right),
\]
where the product is over primes. A numerical truncation through 30,000 gives \(0.02935013\). The rational enclosure uses the exact finite product through 47 and a bound for its entire tail. [Local test](HosoyaInertOrderGap.lean) · [Euler product](HosoyaInertGapEulerProduct.lean) · [Infinite tail enclosure](HosoyaInertGapEnclosure.lean)

## Exact meaning for an unrestricted divisor

Suppose \(p\mid U_n\) and put \(g=z/T=\gcd(n,z)\). At any auxiliary prime satisfying the local test, \(v_\ell(n)=k-h\) is odd. A sum of two squares has even valuation at every such prime. More precisely, let \(K\) be the product of the primes congruent to 3 modulo 4 that occur to odd exponent in \(g\). A local gap exists exactly when \(\gcd(K,T)>1\). Thus \(p\) divides a term at a sum of two squares exactly when there is no local gap and \(n/g\equiv K\bmod\gcd(T,4)\). If \(4\nmid T\), absence of a gap is sufficient. For example, \(19\mid U_{12}\) but 19 divides no term at a two-square index. [Gap and carrier criterion](HosoyaInertGapCarrierCriterion.lean) · [Earlier finite index test](SquareSumIndexSupport.md) · [Example at 19](HosoyaSquareSumPrimeClasses.lean)

## Counting the local obstructions

Four Dickson root counts detect the two specified valuations and the condition \(\ell^{k+1}\mid M\). A full lower target fibre followed by an empty upper fibre forces the common affine multiplier to be one modulo \(\ell^{k+1}\). Both polynomial root actions then become translations. Their independent exact divisibilities give a density of \((\ell-1)/\ell^{h+2k+2}\) for this pair \(h\le k\). For \(k=h+2t+1\) the sum over \(h,t\ge0\) is the displayed local Euler factor's excluded mass. Reduction of the common motion at the product of distinct odd prime powers gives independence on every finite bank. [Root tests](HosoyaInertGapRootTests.lean) · [Translation count](HosoyaInertGapAffineMass.lean) · [Finite local means](HosoyaInertGapCellDensities.lean) · [Independence](HosoyaInertGapFiniteProducts.lean)

For a fixed auxiliary prime, a gap beyond the depth cutoff forces a full target fibre at a high power. Its density is \(1/(d\varphi(d))\) at odd level \(d\). For unbounded auxiliary primes the gap forces \(\ell^2\mid p-1\) or \(\ell^2\mid p+1\). The existing prime-square sieve bounds the relative count of all such primes with \(\ell>L\) by a constant times \(1/L\). These two bounds pass from finite Galois statistics to the ordinary prime density without a uniform short-conductor estimate. [Deep targets](HosoyaInertGapDeepTargets.lean) · [Depth limit](HosoyaInertGapDepthLimit.lean) · [Square-divisor tail](HosoyaInertGapSquareTail.lean) · [Prime-square sieve](../1104.1579/CunninghamPrimeSquareTails.lean)

An independent computation of the two torus orders found 102 qualifying primes among the 3,240 primes \(11<p\le30{,}000\). For 68 of the 102, \(T\mid z\), so they divide unrestricted terms. Checking the canonical recurrence at all indices in one divisibility period for each \(11<p<8{,}000\) confirmed the valuation obstruction at every hit. Explicit affine enumeration also reproduced the cell masses at levels \(3^2,3^3,3^4,7^2,11^2\). The study by Cubre and Rouse treats prime divisors of Fibonacci entry points. The canonical problem asks when a prime equals a sequence term. [Cubre and Rouse](https://arxiv.org/abs/1212.6221) · [Source paper](https://arxiv.org/abs/2211.10788) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156)

## Replay

The ordinary prime mean uses the TauCeti port at `bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a`. Its 197 required external modules have source and kernel receipts. Use the [pinned degree-one prime ideal theorem replay](../../erdos/478/replay-natural-density) and the [ordinary prime count adapter](../../erdos/478/Erdos478NaturalDensity.lean.in). Materialize the TauCeti-dependent notebook templates in the snapshot, including `HosoyaInertGapGlobalDensity.lean.in` as its adjacent Lean file. Pass `HosoyaInertGapGlobalDensity` to the [notebook runner](../../README.md#replay) with the pinned TauCeti object and source roots.

Lean 4.33.1 rebuilt and independently kernel-replayed all 223 notebook modules. The 968 axiom reports covered 88 named comparisons. 10 reports were axiom-free and the others used only `propext`, `Classical.choice`, and `Quot.sound`. All 285 recursively resolved Formal Conjectures sources matched the pin.

Codex assisted with the formalization.
