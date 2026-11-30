# Fibonacci coindex and the number of Dickson roots

For a prime \(p>11\), let \(\rho_p\) be the least positive index with \(p\mid F_{\rho_p}\), let \(M_p\) be the unique member of \(\{p-1,p+1\}\) divisible by \(\rho_p\), and write \(I_p=M_p/\rho_p\). For every positive integer \(n\), put \(g=\gcd(n,M_p)\). The equation \(D_n(x)=-3\) over \(\mathbb F_p\) has **exactly \(g\) distinct solutions if \(g\mid I_p\), and none otherwise**. Here \(D_n\) is the Dickson polynomial with parameter one. In particular, \(n\mid I_p\) exactly when all \(n\) roots are present. This works for even degrees and for \(p\mid n\) as well. [Root count](HosoyaCoindexSourceRoots.lean) · [Equivalent Fibonacci congruences](HosoyaCoindexRankTest.lean) · [Integral source polynomial](HosoyaCoindexSourceTests.lean)

For each fixed odd \(n\ge1\) the following relative natural densities among all primes are unconditional.

| Primes counted | Density |
| --- | --- |
| \(p>11\) and \(n\mid I_p\) | \(1/(n\varphi(n))\) |
| \(p>11\), \(n\mid I_p\), and \(11D_n(y)=27\) has a solution modulo \(p\) | \(1/(n^2\varphi(n))\) |

Consequently exactly a fraction \(1/n\) of the primes with \(n\mid I_p\) pass the target test in the limit. Every prime divisor of a canonical Lucas–Fibonacci term in this population must pass. For every \(\varepsilon>0\), the fraction dividing any such term is therefore below \(1/n+\varepsilon\) for all sufficiently large sample sizes. The estimate concerns distinct prime divisors. The infinitude of prime values of \(F_m+L_{m+1}\) remains open. [Ordinary density and upper bound](HosoyaCoindexOrdinaryLaw.lean.in) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Counting roots and primes

A lift \(u\) of trace \(-3\) lies in the split or norm-one cyclic group of order \(M_p\), and its order is \(\rho_p\). Since \(u\ne u^{-1}\), each source root has exactly one oriented lift \(z\) with \(z^n=u\). In a finite cyclic group of order \(M\), the power map has kernel size \(\gcd(n,M)\). Its image is the kernel of the power \(M/\gcd(n,M)\). These two facts give the root count without any separability assumption on \(D_n(X)+3\) in characteristic \(p\). [Cyclic power fibres](HosoyaCyclicPowerFibres.lean) · [Trace and Frobenius](HosoyaPrimeFieldTraceLifts.lean) · [Bijection of fibres](HosoyaTracePowerFibres.lean)

At an odd level the earlier joint Frobenius law has a uniform unit slope modulo \(n\) and two independent shifts. Fixing every source root forces slope one and source shift zero. Among these motions a target root exists exactly when the target shift also vanishes. Counting the two sets of motions and applying the ordinary prime average gives the displayed densities. For general Lucas sequences, Sanna's Frobenius criterion relates divisibility of the index of appearance to a Kummer extension. Moree and Stevenhagen study the Lagarias divisor problem via simultaneous power conditions. The finite-field argument here identifies the residual-index event with the full source fibre in the checked joint root law. [Finite affine count](HosoyaFullSourceMotion.lean) · [Odd-level joint law](HosoyaOddJointRootLaw.lean) · [Sanna, Lemma 3.5](https://iris.polito.it/retrieve/handle/11583/2984823/322b7d9f-cc05-4a41-b5c1-1ac9589729ad/temp.pdf) · [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253)

## Replay

A direct finite-field calculation matched 7,626 root counts at all 246 primes \(11<p\le1600\) and all degrees from 1 through 31. It evaluated Dickson's recurrence at every residue and computed the Fibonacci rank independently.

Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the pinned arithmetic-distribution port's Lean directory. The ordinary-density proof uses the degree-one prime ideal theorem. [Pinned port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Natural-density adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

~~~sh
(cd "$PORT_LEAN" && lake build \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for file in "$snapshot/research/arxiv/2211.10788/HosoyaCoindexOrdinaryLaw.lean" \
  "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"; do
  cp "$file.in" "$file"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaCoindexOrdinaryLaw
' sh "$PORT_LEAN" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 78 notebook modules, including a separate audit of 42 named declarations. All 278 printed reports used at most `propext`, `Classical.choice` and `Quot.sound`. 3 reports were axiom-free. All 282 compiler-resolved Formal Conjectures sources matched the pin, including the root-level imports. All 197 required TauCeti source and object receipts matched the independently kernel-replayed port.

The live DeepMind sequence declaration matched the pinned source. The original issue and statement PR concern prime values. The Open Math Agents search also returned OEIS index-of-appearance tasks, and the 26,798 Left to Solve records contained no matching Lucas–Fibonacci entry. The earlier notebook density counts a necessary odd-level test over all primes. Here the denominator is the population with coindex divisible by the level, identified by the exact number of source roots. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Earlier odd-level test](https://github.com/vincentkoc/solved-conjectures/pull/584)

Codex assisted with the formalization.