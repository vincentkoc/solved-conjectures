# Prime inputs for polynomial divisors of the Hosoya upper diagonal

Let $U_n=2F_n+F_{n+2}=F_n+L_{n+1}$, and fix a positive integer $d$. For every nonzero integer polynomial $f$, there is a constant $C(f,d)$ such that, for all sufficiently large $X$ and **every** offset $r\ge0$,

$$
\sum_{p\le X,\;p\text{ prime}}\#\{q\text{ prime}: q\mid f(p),\ q\mid U_{r+dp}\}\le C(f,d)\,\pi(X).
$$

At a zero of $f$, the summand is defined to be zero, following Lean's `Nat.primeFactors` convention. The earlier notebook result averaged over integers. Here the averaging set is the ordinary primes and $r$ may depend on $X$. DeepMind's conjecture asks for infinitely many distinct **prime values** of $U_n$ and remains open. [Prime-input theorem](HosoyaUnconditionalPrimeInputMean.lean.in) · [Integer-input result](HosoyaPolynomialSharedPrimeMean.lean) · [Canonical definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Uniform families and Cunningham sites

Write $y=\lfloor X^{1/8}\rfloor$. In `uniform_prime_mean`, the same constant works for every $f$ of degree at most $D$ satisfying $|f(p)|\le y^A$ on the sampled primes, provided $f\bmod q$ is a nonzero polynomial at every prime $q\ge B$. Only $A,D,B,d$ are fixed. The leading coefficient may grow with $X$. [Family bound](HosoyaPrimeInputMean.lean) · [Unconditional declarations](HosoyaUnconditionalPrimeInputMean.lean.in)

For each prime seed $p$, take both Cunningham orbits $2^jp\pm(2^j-1)$ at sites $1\le j\le H(X)$, where $H(X)=o(\log\log X)$. Assign each sign and site an arbitrary offset $r_{X,\pm,j}$. For each $\varepsilon>0$, all but $o(\pi(X))$ prime seeds $p\le X$ have, **at every selected site**, at least $(1-\varepsilon)\log\log X$ distinct prime divisors each of which is coprime to the seed, all other selected sites and $U_{r_{X,\pm,j}+dp}$. The offsets are chosen for the sample and may differ between sites. Jones's exact-chain predicates require primes at the initial sites and a nonprime at the next site. Their infinitude is open. [Site polynomials and divisors](HosoyaPrimeInputOrbitPolynomials.lean) · [Simultaneous density](HosoyaPrimeInputSurvivingDensity.lean) · [Earlier private-factor normal order](../1104.1579/PrimeOrbitFactorOrder.md)

The condition that $f$ be nonconstant alone cannot force almost all of its distinct factors to miss $U$ on prime inputs. For $f(X)=2X$, every odd prime $p$ gives exactly two distinct factors. Since $2\mid U_{1+3p}$, at most one of the two misses the recurrence. [Exact counterexample](HosoyaDoubledPrimeObstruction.lean)

## Proof

Let $z(q)$ be the Fibonacci rank of apparition and set $M(q)=qz(q)$. Divisibility of both values depends on the input modulo $M(q)$. The rank bound $z(q)\le q+1$ makes $M(q)$ injective on odd primes. If $q<t$ were odd primes with equal moduli, then $t$ would divide $z(q)$, forcing $t\le q+1$. Above the finite exceptions, a period has at most $(d+1)\deg f$ joint residue classes. Reducing the coefficients to least nonnegative representatives gives this bound even when $q$ divides the leading coefficient. [Rank moduli](HosoyaPrimeInputModuli.lean) · [Period bound](HosoyaPrimeInputPeriod.lean)

The rank shell estimate and a bound on $m/\varphi(m)$ give $\sum_{q\ge K^2}1/\varphi(M(q))\ll(1+\log K)/K$ over arbitrary finite sets of primes. For $q<y$, we have $M(q)\le y^2$. Injectivity charges the discrepancies of these moduli once each in Bombieri–Vinogradov. A nonunit residue class contains at most one prime. The height bound allows at most $A$ distinct divisors $q\ge y$ per nonzero value. Summing gives the first moment. Applying Markov's inequality at the $2H$ sites costs $O(H/\log\log X)$ in relative prime density. [Totient tail](HosoyaPrimeInputRankMass.lean) · [Progression counts](HosoyaPrimeInputAPCounts.lean) · [Finite sieve](HosoyaPrimeInputFiniteSieve.lean)

Jha and Sanna study the fixed gcd of $p-1$ and $F_{p-1}$. Jha and Nath prove moment asymptotics for the logarithm of the gcd of $p-1$ with a Lucas sequence at $p-1$. Mastrostefano and Sanna study polynomial images and recurrences at integer inputs. The result here bounds a count of distinct factors at prime inputs, uniformly in a moving Hosoya offset. [Jha–Sanna](https://arxiv.org/abs/2204.05161) · [Jha–Nath](https://arxiv.org/abs/2207.00825) · [Mastrostefano–Sanna](https://arxiv.org/abs/1805.05114)

## Verification

A separate finite calculation tested 1,229 prime inputs through 10,000 for five polynomials, three offsets and two steps, making 113,976 prime-factor membership checks. It also tested the rank-period reduction 27,270 times and the obstruction on all 1,228 odd prime inputs. At depths 3 and 7, direct divisibility at 24,580 orbit sites identified 34,134 private factors, of which 304 also divided the site-specific Hosoya values.

The ordinary prime-counting distribution theorem comes from Jonas Whidden's Bombieri–Vinogradov formalization at `7a1748306e026825ed6a5555516cc2f28989b2ac`. Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. From the notebook root, set `FC` and `BV` to their pinned checkouts. [External theorem](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean) · [External dependency pins](../1104.1579/PrescribedTerminalPrimes.md#scope-and-replay)

```sh
(cd "$BV" && lake build Solution)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
module=HosoyaUnconditionalPrimeInputMean
proof="$snapshot/research/arxiv/2211.10788/$module.lean"
cp "$proof.in" "$proof"
bv_path=$(cd "$BV" && lake env printenv LEAN_PATH)
bv_src=$(cd "$BV" && lake env printenv LEAN_SRC_PATH)
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$2:$LEAN_SRC_PATH"
  python3 "$3/scripts/replay-research" "$4" HosoyaDoubledPrimeObstruction
' sh "$bv_path" "$bv_src" "$snapshot" "$module")
```

A clean build and independent LeanChecker replay covered all 38 notebook modules. All 92 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. A separate audit checked all 18 new public theorems by name. All 285 transitive Formal Conjectures source blobs matched the pinned revision. The 916 external sources matched the previously kernel-replayed closure, with source-set SHA-256 `1f6008b734783d61bde69b225e18054bbb22891dda6e1d7d965a99a44b5d7146`.

Live checks found the pinned Hosoya and Cunningham source blobs unchanged. The Hosoya issue and PR formalize the prime-value question. Searches of OMA found no matching prime-input result, and 20,970 LTS solved records contained no match for the Hosoya target. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
