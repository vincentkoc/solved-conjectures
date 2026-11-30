# Sparse indices and the almost-prime divisor spectrum

Let \(U_n=2F_n+F_{n+2}\), the Lucas–Fibonacci sum in the pinned conjecture. Fix \(K\ge0\). Outside a single set of primes of relative natural density zero, the following are equivalent for **every** \(0\le k\le K\).

- The prime \(p\) divides at least one \(U_n\) with \(n>0\) and exactly \(k\) prime factors, counted with multiplicity.
- It divides \(U_n\) for arbitrarily large indices of that same factor count.
- The target order \(o_p\) divides the Fibonacci rank of apparition \(z_p\), and \(\Omega(z_p/o_p)<k\).

Here \(o_p\) is the order attached to Dickson trace \(27/11\) for \(p>11\). In particular, semiprime occupancy agrees almost everywhere with \(o_p\mid z_p\) and \(z_p/o_p\) equal to 1 or a prime. Each layer has the same relative density as its order condition whenever either limit exists. The existence or value of those densities and the infinitude of prime values of \(U_n\) remain open. [Source paper](https://arxiv.org/abs/2211.10788) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Exact recurrence criterion](HosoyaPrimeIndexOrderCriterion.lean) · [Density comparison](HosoyaBoundedFactorSpectrum.lean.in)

The underlying estimate applies to any fixed set \(S\) of positive indices of natural density zero. For each fixed positive integer \(L\), the output primes admitting any \(n\in S\) with \(p\mid U_n\) and \(n o_p\le L(p+1)\) have relative density zero. For \(p\le X\), put \(r=\lfloor\sqrt X\rfloor+1\). At indices \(n\le LMr\), the sum of logarithmic heights over the sparse set is \(o(X)\) for fixed \(L,M\). A larger index forces \(o_p\le r/M\). Each such prime divides the positive target norm at \(o_p\), and their total logarithmic weight is \(O(X/M^2)\). For \(p>\sqrt X\), dividing by \(\frac12\log X\) and applying the Chebyshev lower bound for \(\pi(X)\) controls the prime proportion. The remaining small primes are negligible, and \(M\) is arbitrary. [Finite height bound](HosoyaSparseWitnessWeights.lean.in) · [Index and order split](HosoyaSparseOrderCover.lean.in) · [Density estimate](HosoyaSparseOrderDensity.lean.in)

An isolated \(k\)-almost-prime hit must occur at \(n=z_p/o_p\), where \(z_p\le p+1\). The positive integers with \(\Omega(n)\le K\) form a sparse set. For the induction, choose a fixed integer \(B\) with arbitrarily small \(\varphi(B)/B\). An input with at most \(K+1\) prime factors is either coprime to \(B\) or a multiple \(pm\) of some prime factor of \(B\) with \(\Omega(m)\le K\). The coprime classes have density \(\varphi(B)/B\), and the remaining finite union has density zero by induction. [Totient ratio](HosoyaSmallTotientCutoffs.lean) · [Integer cover](HosoyaLightIndexCover.lean.in) · [Sparse factor layers](HosoyaLightIndexDensity.lean.in)

Exceptions occur. Among the 9,587 primes \(11<p\le100{,}000\), an independent computation found 4,555 recurring semiprime-index divisors and one isolated semiprime-index divisor, \(7039\) at \(n=46=2\cdot23\). Lean checks that \(46\) is the only semiprime index for this prime using exact Fibonacci divisibilities. [Checked example](HosoyaIsolatedSemiprimeExample.lean)

The independent replay checked 162 notebook modules against 282 pinned upstream sources and revalidated 355 external module receipts. Its 595 axiom reports include all 39 named comparisons. Nine reports are axiom-free, and all others use only `propext`, `Classical.choice` and `Quot.sound`.

The [isolated prime-index theorem](https://github.com/vincentkoc/solved-conjectures/pull/1141) treats the first layer. The sparse-index estimate here controls all layers in a fixed finite range at once. The ordinary prime-count estimates use the [pinned TauCeti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean).

With the port compiled on the notebook’s mathlib pin, set `PORT_LEAN` to its Lean project directory and `FC` to the pinned Formal Conjectures checkout. Run from the notebook root.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaGlobalRankRanges HosoyaInertRankWindow HosoyaIsolatedIndexRanges \
  HosoyaIsolatedPrimeCover HosoyaIsolatedPrimeNegligibility HosoyaPrimeDensityComparison \
  HosoyaPrimeInputCutoff HosoyaRankProgressionSieve HosoyaSplitObstructionRanges \
  HosoyaSplitSourceTail HosoyaBoundedFactorSpectrum HosoyaLightIndexCover \
  HosoyaLightIndexDensity HosoyaSparseOrderCover HosoyaSparseOrderDensity \
  HosoyaSparseWitnessWeights; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaBoundedFactorSpectrum HosoyaIsolatedSemiprimeExample
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
