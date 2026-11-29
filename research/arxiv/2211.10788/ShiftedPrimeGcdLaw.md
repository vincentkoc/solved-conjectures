# The distribution of the shifted Hosoya gcd at prime inputs

Write $U_n=2F_n+F_{n+2}$. Fix integers $c\ge0$ and $d\ge1$. For a prime $p\le x$ and an offset $r$, put $G_r(p)=\gcd(p+c,U_{r+d(p+c)})$. Let $P_{x,r}(k)$ be the fraction of primes $p\le x$ with $G_r(p)=k$. There are probability distributions $\mu_r$ on the positive integers such that
$$
\lim_{x\to\infty}\ \sup_{0\le r\le\lfloor\sqrt{x}\rfloor}
  \sum_{k\ge0}|P_{x,r}(k)-\mu_r(k)|=0.
$$
The sum is twice total variation distance. The unconditional declarations are `ordinary_gcd_law` and `ordinary_probability` in `Arxiv.«2211.10788».ShiftedGcdLaw`. The earlier result determined the mean number of distinct common primes. This distribution distinguishes different powers of the same prime. [Ordinary-prime theorems](HosoyaOrdinaryPrimeGcdLaw.lean.in) · [Earlier mean](ShiftedPrimeDivisorMean.md)

## Finite formulas

Let $z(m)$ be the least positive $t$ for which $m\mid F_t$ and put $D(m)=m z(m)$. For each $j$, take $a$ uniformly from the reduced residues modulo $D(j!)$ and compute $\gcd(j!,G_r(a))$. The resulting histogram converges to $\mu_r$ in total variation, uniformly over **all** offsets $r\ge0$. The declaration is `uniform_residue_models`. [Periodicity](HosoyaShiftedGcdTruncation.lean) · [Residue models](HosoyaShiftedGcdResidueModels.lean) · [Uniform completion](HosoyaPrimeGcdModelLimit.lean)

Every individual divisibility probability already has a finite formula. For $m\ge1$,
$$
\sum_{k:\,m\mid k}\mu_r(k)=
\frac{\#\{0\le a<D(m):\,\gcd(a,D(m))=1,\ m\mid G_r(a)\}}{\varphi(D(m))}.
$$
For example, $m=12$, $c=1$, $r=7$, $d=3$ give $D(12)=144$ and probability $1/4$. Here $U_7=60$ and $z(12)=12$. Whenever $12\mid a+1$, the shifted index is $7$ modulo $12$, so its Hosoya value is divisible by $12$. Exactly 12 of the 48 reduced classes modulo $144$ have $a\equiv-1\pmod{12}$. The formula for $m=1$ includes the unique reduced class modulo one. [Divisibility theorem](HosoyaPrimeGcdDivisibilityLaw.lean) · [Event probabilities](HosoyaGcdEventMass.lean)

## Control of large gcds

If $G_r(p)$ differs from its gcd with $j!$, choose a prime power in $G_r(p)$ whose exponent exceeds that in $j!$. For $j\ge B^{n+1}$, either a common prime is at least $B$, or $q^{n+1}\mid p+c$ for some prime $q\le B$. The first possibility has vanishing probability uniformly in $r\le\sqrt{x}$ by the shifted-prime tail estimate. For fixed $B,n$, each small prime contributes at most $1/\varphi(q^{n+1})+o(1)$ by prime residue equidistribution, and $\varphi(q^{n+1})\ge 2^n$. Choosing $B$ first and $n$ second controls both errors. [Tail estimate](HosoyaShiftedTailEstimate.lean) · [Prime powers](HosoyaShiftedGcdPrimePowers.lean) · [Uniform truncation](HosoyaPrimeGcdTightness.lean)

The full-mass conclusion uses completeness of $\ell^1$. To compare two finite models at a fixed $r$, take one prime sample size large enough that $r\le\sqrt{x}$ and both finite residue tests are accurate. The resulting Cauchy bound is independent of $r$. Each finite model has nonnegative coordinates, norm one and zero mass at zero. [Probability and total variation](HosoyaPrimeGcdProbability.lean)

There is a direct consequence for prime values on these inputs. The recurrence and $U_0=1$, $U_1=4$ give $U_n>n$ by induction. Thus $U_{r+d(p+c)}>p+c$ and primality forces $G_r(p)=1$. Applying the total variation bound to the singleton $\{1\}$ bounds the proportion of prime values among these prime inputs by $\mu_r(1)+o(1)$, uniformly for $r\le\sqrt{x}$. The declaration `ordinary_prime_value_upper` gives this bound on the restricted family of indices.

DeepMind asks whether infinitely many distinct primes occur as $U_n$. The distribution of shared divisors at shifted prime inputs leaves that question open. Related work of Jha and Sanna treats $\gcd(p-1,F_{p-1})$ at primes. The sequence, the shift and the uniformity statement differ here. The notebook previously treated exact gcd densities at ordinary integer indices. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original prime-values question](https://arxiv.org/abs/2211.10788) · [Jha and Sanna](https://arxiv.org/abs/2204.05161) · [Integer-index densities](ExactGcdDensities.md)

## Verification

Direct fast-doubling Fibonacci calculations tested 101,647 prime, parameter and modulus combinations up to $p\le9000$. For 13 moduli and seven triples $(c,r,d)$, a second check enumerated 44,884 residue states and verified both the period shift and the divisibility criterion. Six factorial cutoffs produced 3,634 clipping mismatches. Each exhibited a large common prime or the required small prime power.

Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`, and Jonas Whidden's Bombieri–Vinogradov proof `7a1748306e026825ed6a5555516cc2f28989b2ac`. Set `FC` and `BV` to the pinned checkouts. [External prime-counting theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [Dependency pins](../1104.1579/PrescribedTerminalPrimes.md#scope-and-replay)

~~~sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=HosoyaOrdinaryPrimeGcdLaw
proof="$snapshot/research/arxiv/2211.10788/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4"
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
~~~

A fresh build and independent LeanChecker replay covered 49 proof modules and a separate audit module naming all 37 new public theorems. The 171 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All 285 compiler-resolved Formal Conjectures sources matched the pin. The 916 external source hashes matched the independently replayed Bombieri–Vinogradov closure.

The live DeepMind statement matched its pinned blob. Its issue and PR formalize the original prime-values question. Searches found no matching full shifted-prime gcd law in Open Math Agents or among 21,801 LTS solved records. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [LTS solved feed](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
