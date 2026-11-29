# Counting power-rough paired Cunningham prefixes

Start the two Cunningham recurrences at the same prime $p$. For a fixed positive length $k$, form
\[
P_k(p)=\prod_{i<k} T_i^+(p)T_i^-(p),\qquad D_k=\gcd_{p\ {\rm prime}} P_k(p).
\]
Both copies of the seed occur in this product. Put $L_k=8(288(2k-2)+29)$. Count the primes $p\le X$ for which every prime $q\mid P_k(p)/D_k$ satisfies $X<q^{L_k}$. For all sufficiently large natural $X$, this count lies between $c_k X/(\log X)^{2k-1}$ and $C_k X/(\log X)^{2k-1}$ for some $0<c_k,C_k$. The two inequalities give the order of growth. The constants in the inequalities may differ. [Unconditional theorem](CunninghamPairedRoughPrimeSeeds.lean.in) · [Definition of the counted set](CunninghamPairedRoughLowerBound.lean) · [Fixed divisor on prime seeds](CunninghamPairedFixedDivisor.lean)

The pinned Jones declarations require prime terms at all $i<k$ and a nonprime term at $i=k$ for one of the two recurrences. Here both canonical recurrences are evaluated through $k-1$. The quotient controls excess prime factors above their forced common multiplicities. For $k=2$, every prime seed has $3\mid P_2(p)$. Seeds $7$ and $13$ agree modulo $3$, yet their products have $3$-adic valuations $1$ and $3$. The lower bound requires a progression modulo prime powers to fix the valuations. The earlier fixed-divisor theorem supplied infinitude for every fixed roughness cutoff. [Pinned Jones predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579) · [Progression realizing the valuations](CunninghamResidualProgression.lean)

## Proof

For $n=k-1$, and every prime $q>2^{n+1}$ with $q>2$, the nonseed terms forbid exactly $2n$ nonzero residue classes. Multiplication by $2^n$ followed by addition of $2^n$ sends their labels to $2^{n-i}$ and $2^{n+1}-2^{n-i}$, for $1\le i\le n$. These are distinct integers between $0$ and $q$. For sufficiently large $q$ every such hit divides the quotient. In the lower bound we discard seeds $p\le\sqrt X$ so the prime seed itself cannot contribute a divisor in the sieving range. [Distinct classes](CunninghamDistinctPairedResidues.lean) · [Divisor witnesses](CunninghamResidualPrimeWitness.lean) · [Small seeds](CunninghamDiscardSmallSeeds.lean)

The finite sieve estimates prime counts in an arbitrary fixed reduced progression. Alternating Bonferroni weights on disjoint bands give lower and upper estimates in terms of the same Euler product. The weighted Bombieri–Vinogradov error estimate controls the residue-class sums. Mertens' bounds yield one inverse logarithm per nonseed class and Chebyshev's prime counts supply the remaining factor. Quadratically spaced cutoffs cover every sufficiently large $X$. This is an application of the classical sieve and distribution theorems. [Finite sieve](CunninghamFixedProgressionSieve.lean) · [Euler product lower bound](CunninghamPrimeSieveProductMass.lean) · [Euler product upper bound](CunninghamFullWidthProductBound.lean) · [Quantitative upper theorem](CunninghamPairedRoughUpperBound.lean) · [Distribution adapter](CunninghamPrimeSieveDistribution.lean)

An independent integer check used every prime seed in $(10^6,2\cdot10^6]$. For $k=2,3,5,8$ the fixed divisors were $3,3,45,6075$. The numbers of quotients with no prime factor at most $23$ were $7338,1497,124,5$, respectively. This checks a finite cutoff on the normalized product.

## Replay

The two-sided bound imports Jonas Whidden's checked prime-counting Bombieri–Vinogradov theorem. The external input and dependency pins are the ones in the prescribed-terminal proof. Set `BV` to that external checkout and `FC` to the pinned Formal Conjectures checkout. Run from the notebook root. [External theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [External closure and receipts](PrescribedTerminalPrimes.md#scope-and-replay)

~~~sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=CunninghamPairedRoughPrimeSeeds
proof="$snapshot/research/arxiv/1104.1579/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 37 notebook proof modules and a separate audit module. All 134 axiom reports, including the 47 named declarations, used only `propext`, `Classical.choice` and `Quot.sound` or a subset. The 287 recursively resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, including the top-level imports. Mathlib matched `0df444a360eaa60ab8c11dca51a86af692955474`. The 916 frozen external sources and their kernel-replay receipts matched the previously audited distribution closure with SHA-256 `1f6008b734783d61bde69b225e18054bbb22891dda6e1d7d965a99a44b5d7146`.

The live and pinned DeepMind files matched at blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. Left to Solve listed three reductions of the two exact-length conjectures among 26,024 solved records. Open Math Agents returned the corresponding reduction threads. The earlier notebook results give fixed-cutoff roughness and the common fixed divisor. The live searches found no matching count for the quotient at a fixed power of the seed bound. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical formalization](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Paired roughness criterion](https://github.com/vincentkoc/solved-conjectures/pull/436) · [Paired fixed divisor](https://github.com/vincentkoc/solved-conjectures/pull/788) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
