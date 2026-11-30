# Reading composite odd index moduli in the upper Lucas–Fibonacci sequence

For the bilateral extension of $U_n=F_n+L_{n+1}$, write $\Omega(m)$ for the number of prime factors of a nonzero natural number $m$, counted with multiplicity. Fix a natural candidate $y$, a nonnegative integer $k$, an index cutoff $K$ and any finite set of prime moduli to omit. Suppose each remaining prime modulus admits an odd index $n>K$ with $\Omega(n)=k$ and $U_n\equiv y\pmod p$, where $p$ is the tested prime. This holds exactly when at least one of the following is true.

- $y=U_n$ for some such positive index.
- $y=U_w$ for a signed odd index $w$ with $\Omega(|w|)<k$.

If the representing indices must be arbitrarily large for each prime, exactly the second class survives. For $31=U_{-7}$ this requires $k\ge2$. At $U_{3^e}$ the threshold is $k>e$. [Cofinite prime tests](LucasFibonacciOddAlmostPrimeModuli.lean) · [Exact thresholds](HosoyaOddIndexFactorThreshold.lean) · [Prime-index antecedent](PrimeIndexPrimeModuli.md)

For every odd $m\ge1$ a set of primes of relative natural density
\[
\frac{\varphi(m)}{2m\varphi(55m)}
\]
recovers residues of odd indices modulo $m$. These primes satisfy $p\equiv1\bmod 55m$, $p\equiv3\bmod4$, and $\gcd(m,I_p)=1$, where $I_p=(p-1)/z(p)$ and $z(p)$ is the Fibonacci rank. The density is for this specified set. The Binet formula and the nonsquareness of 11 at those primes imply that equality of two odd-index residues forces the indices to agree modulo $m$. [Prime conditions](HosoyaReaderPrimeEvent.lean) · [Ordinary relative density](HosoyaOddReaderPrimeDensity.lean.in) · [Signed indices](HosoyaPrimeModulusIndexReading.lean)

## Proof

Set $n=55m$. The field at level $4n$ supports a finite Frobenius test for splitting in the $n$th cyclotomic field, the imaginary quadratic sign, and all the prime divisors of $m$. Once the cyclotomic slope is 1, the coindex restrictions say that a uniformly distributed residue is a unit modulo $m$. The three proportions in the joint group count are $1/\varphi(n)$, $1/2$ and $\varphi(m)/m$. The proof computes the joint average in the Galois group before passing to primes. [Test polynomials](HosoyaCompositeReaderTest.lean) · [Residue count](HosoyaReaderResidueMass.lean) · [Galois average](HosoyaCompositeReaderMass.lean) · [Prime distribution](HosoyaOddRankReaderLaw.lean)

For the forward implication, the earlier cofinite prime tests for odd indices supply a signed odd representative $w$. A prime from the specified class for $m=|w|$ forces $|w|\mid n$. A proper multiple has at least one more prime factor. Choosing the modulus larger than the finitely many possible values at bounded indices turns a remaining congruence into equality. Conversely, when $\Omega(|w|)<k$, Dirichlet's theorem supplies an additional prime in a prescribed residue class after assigning the other factors. Taking the index congruent to $w$ modulo twice the recurrence period preserves oddness and the value modulo the original modulus. [Integer factors](HosoyaAlmostPrimeParameters.lean) · [Index recovery and construction](HosoyaOddFactorIndexWitnesses.lean)

The pinned upstream statement asks whether infinitely many primes equal $U_n$ at natural indices. Here the prescribed factor count belongs to the index. The infinitude of prime sequence values remains open. [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Source paper](https://arxiv.org/abs/2211.10788)

Independent finite-field computations counted the specified primes for 14 odd moduli, including 9, 25, 45 and 165. For $m=15$ the least qualifying prime was 4,951. The finite counts check the classification; the density follows from the proof.

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed 168 notebook modules. The independent audit covered 51 named declarations. All 678 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`, including one axiom-free report. All 283 recursively resolved Formal Conjectures sources matched the pinned Git blobs, including the umbrella imports. The 197 external TauCeti source and object identities matched the independent kernel receipts.

The pinned Lucas–Fibonacci declaration matched the live DeepMind source. Its statement PR and issue concern infinitude of prime values. Targeted DeepMind, Open Math Agents and personal notebook searches found the earlier prime-index classification and polynomial-index results. None of 27,375 Left to Solve records matched the sequence search. [DeepMind statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Prime-index classification](https://github.com/vincentkoc/solved-conjectures/pull/940) · [Polynomial indices](https://github.com/vincentkoc/solved-conjectures/pull/856) · [Almost-prime parameters](https://github.com/vincentkoc/solved-conjectures/pull/835)

For the classification, use the ordinary notebook runner. The quantitative prime share additionally uses the Tau Ceti port at commit `bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a`. With its Lean directory in `PORT_LEAN`, materialize the two templates in a disposable notebook snapshot. [Pinned Tau Ceti source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Prime ideal theorem adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaOddIndexFactorThreshold)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for path in research/erdos/478/Erdos478NaturalDensity research/arxiv/2211.10788/HosoyaOddReaderPrimeDensity; do
  cp "$snapshot/$path.lean.in" "$snapshot/$path.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaOddReaderPrimeDensity
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
