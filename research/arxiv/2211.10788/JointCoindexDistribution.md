# Prime divisors at almost-prime indices and the joint coindex distribution

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). For \(p>11\) prime, put \(N_p=p-(5/p)\), let \(z_p\) be the Fibonacci rank of apparition, and let \(o_p\) be the order of a lift of the trace \(27/11\) in the same cyclic torus. Write \(I_p=N_p/z_p\) and \(J_p=N_p/o_p\). The following is a **conditional** theorem about divisors of terms. DeepMind asks whether infinitely many primes are equal to a term \(U_n\). That question remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Source paper](https://arxiv.org/abs/2211.10788)

Assume that for some fixed \(C\ge0\), each of the two counts
\[
 \#\{11<p\le X:p\text{ prime},\ q\mid I_p\},\qquad
 \#\{11<p\le X:p\text{ prime},\ q\mid J_p\}
\]
is at most \(C X/[q(q-1)\log X]+C\sqrt X(\log X)^2\), for every sufficiently large \(X\) and every prime \(11<q\le\sqrt X/(\log X)^4\). The proof supplies the other conductor ranges and the estimates for deep powers of each fixed prime. It also supplies the fixed-progression prime number theorem input. [Two hypotheses](HosoyaPairedConductorApproximation.lean.in) · [Target tail](HosoyaTargetTailRanges.lean.in) · [Fixed prime powers](HosoyaTargetCoindexTightness.lean.in)

Under these hypotheses, the empirical distribution of \((I_p,J_p)\), normalized by \(\pi(X)\), converges in total variation to a probability law with nonnegative atomic masses \(\mu(i,j)\). For every fixed \(k\), the relative natural density of primes dividing some \(U_n\) with exactly \(k\) prime factors counted with multiplicity is
\[
 \sum_{\substack{i\mid j\\\Omega(j/i)<k}}\mu(i,j).
\]
For prime indices, it is exactly \(\sum_{i\ge1}\mu(i,i)\). These formulas characterize the density without assigning it a numerical value. [Joint law and prime indices](HosoyaJointCoindexLaw.lean.in) · [Atomic weights](HosoyaPairProbabilityWeights.lean.in) · [Almost-prime support comparison](SparseIndexDivisorSpectrum.md)

At every fixed conductor \(K\), count the prime-field roots of the two integral Dickson models at each divisor of \(K\). The greatest divisor giving a full set of roots recovers \(\gcd(K,I_p)\) for the source and \(\gcd(K,J_p)\) for the target. For the target, the two trace lifts satisfy \(v=(7u+24)/11\) and \(v^{-1}=(7u^{-1}+24)/11\). Frobenius fixes both lifts or interchanges both with their inverses. The size of the power fibre of \(v\) in this cyclic torus gives the complete root count, including even conductors. The finite Galois model averages the same test, using fixed roots in the splitting field of the product. Its law at \(K=m!\) converges to \(\mu\) uniformly over **all** subsets of pairs. [Paired orders](HosoyaPairedTorusOrders.lean) · [Complete target fibres](HosoyaCompleteTargetFibres.lean) · [Finite Galois model](HosoyaFiniteCoindexBank.lean.in) · [Uniform convergence](HosoyaPairMassConvergence.lean.in)

For \(q\mid J_p\) above the short range, either \(p\equiv\pm1\bmod q\) puts \(p\) in the middle progression window or \(o_p\le (p+1)/q\) makes \(p\) divide a short target norm. Deep powers \(q^e\mid J_p\) occur in at most two reduced residue classes. These bounds concentrate both indices on the divisors of one fixed integer up to arbitrarily small prime mass. Away from the exceptional set for isolated almost-prime hits, \(o_p\mid z_p\) is equivalent to \(I_p\mid J_p\), with \(z_p/o_p=J_p/I_p\). [Sparse indices](SparseIndexDivisorSpectrum.md) · [Index reversal and layer transfer](HosoyaCoindexLayerDensities.lean.in)

As a finite check, among the 2,257 primes \(11<p\le20{,}000\) there were 297 distinct coindex pairs and 626 primes with equal orders. A direct Dickson enumeration also agreed with the complete fibre formula in 768 cases at primes below 160. These counts concern the torus orders.

For replay, materialize the optional imports in an independent notebook snapshot. Use the Hooley and TauCeti source and object roots in the [global-rank replay](GlobalRankDivisorDensity.md) and the 15-module Wiener root in the [primary-tower replay](PrimaryTowerDensity.md). From the pinned Formal Conjectures Lake environment run the notebook replay script with `HosoyaJointCoindexLaw` as its module argument.

Independent Lean 4.33.1 replay rebuilt and kernel-checked 331 notebook modules. All 283 recursively resolved upstream sources matched the pinned revision. The same declaration comparison ran on development and independent objects. The 1,211 axiom reports covered all 74 named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. Eight reports were axiom-free.

Codex assisted with the formalization.
