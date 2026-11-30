# Isolated prime-index divisors have relative density zero

Write \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). Among primes \(p\le X\), the proportion dividing \(U_q\) for at least one prime index \(q\), but for only finitely many prime indices, tends to zero. More precisely, outside a set of relative prime density zero, \(p\) divides some prime-index term exactly when its Fibonacci rank of apparition equals the order of the norm-one element of trace \(27/11\). Thus the two sets have natural density simultaneously and with the same value whenever either density exists. This leaves both the existence of that density and the infinitude of prime values of \(U_n\) open. [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Source paper](https://arxiv.org/abs/2211.10788) · [Order criterion](PrimeIndexDivisorSupport.md)

The recurrence conclusion holds simultaneously over every periodic filter of the prime indices whose period has all its prime divisors at most \(\lfloor\sqrt X\rfloor\). Apart from \(o(\pi(X))\) primes \(p\le X\), a hit in any such filter guarantees arbitrarily large hits in that same filter. The period itself can be arbitrarily large. More generally, the cutoff may be any \(Y=Y(X)\) with \((Y+3)\pi(Y)/X\to0\), including any \(Y\to\infty\) for which \(Y^2/(X\log Y)\to0\). For each positive modulus \(m\), some filter with \(Y\)-smooth period has a hit and only finitely many hits precisely when either the unfiltered prime indices already have one isolated hit, or \(m\mid U_q\) for a prime \(q\le Y\). In the latter case the filter of multiples of \(q\) singles out that prime index.

For an isolated hit at \(q\) with \(p>11\), write \(z\) for the Fibonacci rank and \(o\) for the target order. Then \(qo=z\mid p-1\) or \(qo=z\mid p+1\). Small \(q\) put \(p\) among prime factors of short terms \(U_q\). Large \(q\) make \(o\) small, and \(p\) divides a positive integer \(11^o(D_o(27/11)-2)\), where \(D_o\) is the Dickson polynomial with parameter one. A two-coordinate recurrence gives this integer height at most \(2^{7o+3}\). Up to order or index \(R\), both cases together contribute at most \(14 R^2\) primes. The middle window uses the unconditional two-sided prime-progression estimate. For the filter exception, summing \(\log U_q\) over prime \(q\le Y\) bounds the number of large output primes. Both arguments use ordinary counts of primes.

A separate finite check found two isolated hits among the 9,587 primes \(11<p\le100{,}000\), namely \(463\) at \(q=29\) and \(487\) at \(q=61\). This computation illustrates the distinction between occurrence and recurrence. The density proof uses the height and progression estimates.

An independent Lean 4.33.1 build replayed all 164 notebook modules. It verified 282 recursively resolved Formal Conjectures source files at the linked revision and revalidated the matched source and kernel receipts for 355 external modules. The unchanged comparison file checked the canonical Fibonacci term, the exact order and periodic-filter hypotheses, and 67 named declarations. Across all replayed modules, 633 axiom reports contained only `propext`, `Classical.choice`, and `Quot.sound`. Ten reports were axiom-free.

The ordinary prime-count estimates use the pinned TauCeti port and its arithmetic-progression sieve. The equal-order test is the one established in the preceding prime-index result. [TauCeti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Prime-index occurrence and recurrence](https://github.com/vincentkoc/solved-conjectures/pull/1133) · [Density transfer](HosoyaPrimeIndexDensityTransfer.lean.in) · [Filter obstruction](HosoyaSmoothFilterObstructions.lean)

With the port compiled on the notebook’s mathlib pin, set `PORT_LEAN` to its Lean project directory and `FC` to the pinned Formal Conjectures checkout. Run from the notebook root.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaGlobalRankRanges HosoyaInertRankWindow HosoyaRankProgressionSieve \
  HosoyaSplitObstructionRanges HosoyaSplitSourceTail HosoyaIsolatedIndexRanges \
  HosoyaIsolatedPrimeCover HosoyaIsolatedPrimeNegligibility HosoyaPrimeDensityComparison \
  HosoyaPrimeIndexDensityTransfer HosoyaPrimeInputCutoff HosoyaSquareRootInputCost \
  HosoyaUniformIndexFilterDensity; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPrimeIndexDensityTransfer
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
