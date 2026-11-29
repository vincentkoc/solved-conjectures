# Which gcd values occur with positive density at prime inputs?

Let $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. Fix integers $c,r\ge0$, $d\ge1$, and $k\ge1$. For a prime $p$, set
$G(p)=\gcd(p+c,U_{r+d(p+c)}).$
The relative density of primes with $G(p)=k$ exists by the notebook’s shifted gcd law. The following finite test decides when that density is positive. Jha and Sanna give a related positivity criterion for $\gcd(p-1,F_{p-1})$. Mastrostefano and Sanna treat gcds sampled over natural-number indices. [Shifted gcd law](ShiftedPrimeGcdLaw.md) · [Mastrostefano and Sanna](https://arxiv.org/abs/1805.05114) · [Jha and Sanna](https://arxiv.org/abs/2204.05161)

## Finite criterion

Choose an even $A>0$ such that $A\mid F_A$ and $k^2\mid A$. The factorial $A=(2(k^2+2))!$ always works. Smaller moduli can be used, for example $A=12$ for $k=1,2$ or $A=36$ for $k=3,6$. Test the units $0\le a<A$ for the condition
$\gcd(A,a+c,U_{r+d(a+c)})=k.$

The following are equivalent.

1. At least one unit passes the test.
2. The relative density of primes with $G(p)=k$ is positive.
3. Infinitely many primes satisfy $G(p)=k$.

If the test fails, every prime witness divides $A$. Consequently a single exact witness $p\nmid A$ certifies positive density. For each fixed admissible modulus $A$ and stride $d$, a common $\eta(A,d)>0$ bounds every positive density from below, uniformly over the shifts $c,r$ and targets $k$ with $k^2\mid A$. This lower bound is existential. The decision test uses only finite arithmetic. [Finite test and exceptional primes](HosoyaPrimeAtomLocalTest.lean) · [Positivity and uniform gap](HosoyaPrimeAtomSupport.lean) · [Unconditional ordinary-prime declarations](HosoyaOrdinaryPrimeAtomSupport.lean.in)

## The unit atom and prime values

For $k=1$, the return $12\mid F_{12}$ leaves four test classes, $1,5,7,11\bmod12$. The mass at one vanishes precisely when $c$ is odd and one of the following holds.

- $3\mid d$ and $r\equiv1\bmod3$.
- $3\nmid c$, $2\mid d$, $3\nmid d$, $r+2cd\equiv1\bmod3$, and $r\equiv3\bmod4$.

There are 112 such triples $(c,r,d)\bmod12$. The first condition accounts for 96 and the second for 16. In these cases, primality of $U_{r+d(p+c)}$ for a prime $p$ forces $p=2$ or $p=3$. In the complementary cases a positive proportion of prime inputs have gcd one. Primality among these surviving inputs is open in general. The canonical DeepMind question asks whether infinitely many **distinct primes** occur as $U_n$ over all natural $n$. [Modulo-twelve computation](HosoyaPrimeAtomTwelve.lean) · [Prime-value consequence](HosoyaPrimeAtomPrimeValues.lean) · [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

For example, $(c,r,d)=(1,3,2)$ satisfies the second obstruction. The exceptional primes both give gcd one. Here $\gcd(3,U_9)=\gcd(3,157)=1$ and $\gcd(4,U_{11})=\gcd(4,411)=1$. These are the only such primes in this progression.

## Why a local witness has positive density

The return $A\mid F_A$ makes the clipped gcd $\gcd(A,G(p))$ periodic modulo $A$. Start in one class attaining $k$. At every prime $q\le Y$ outside $A$, keep residues in which both $p$ and $p+c$ are units modulo $q$. All such $q$ are odd, and at least $q-2$ residues survive. The Chinese remainder theorem combines these choices. With $P$ the product of the sieving primes, the inequality $(q-1)^3\le q^2(q-2)$ gives a lower bound of order $1/(A\log^3 Y)$ for the relative density of the surviving classes. [Two unit conditions](HosoyaShiftedUnitCounts.lean) · [Euler bound](HosoyaPrimeAtomEulerBound.lean) · [Residue construction](HosoyaPrimeAtomResidues.lean)

Suppose now that $G(p)$ exceeds its clipped value $k$ in a surviving class. Any prime $q\mid G(p)/k$ that divides $A$ would give $kq\mid A$: if $q\mid k$ use $k^2\mid A$, and otherwise use coprimality. This contradicts the clipped value. Every other $q\le Y$ was excluded by the residue choice. For $Y=K^2$, the rank-tail estimate bounds the limiting loss by $O_d((1+\log K)/K)$. This is smaller than the retained mass for sufficiently large $K$ depending only on $A,d$. [Mismatch obstruction](HosoyaPrimeAtomObstruction.lean) · [Prime count estimate](HosoyaPrimeAtomSampleBound.lean) · [Comparison of rates](HosoyaPrimeAtomScale.lean)

An independent fast-doubling calculation tested $0\le c<6$, $0\le r<7$, $1\le d\le6$, $1\le k\le10$, and all primes $p\le2000$. Of 2,520 parameter and target combinations, 2,001 had an empty local test. All 138 prime witnesses in those empty cases divided their test modulus. Each of the 519 locally admissible combinations had a prime witness outside its modulus in the sample.

## Replay and source comparison

The unconditional input is Jonas Whidden’s ordinary Bombieri–Vinogradov theorem. Use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`, and the external proof at `7a1748306e026825ed6a5555516cc2f28989b2ac`. From the notebook, follow the shifted gcd law’s replay command with `module=HosoyaOrdinaryPrimeAtomSupport`. [Replay environment](ShiftedPrimeGcdLaw.md) · [Bombieri–Vinogradov proof](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/Solution.lean)

A fresh build and independent kernel replay covered 63 proof modules plus a separate audit naming all 31 new public theorems. All 194 axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. The 285 Lean-resolved Formal Conjectures blobs matched the pin. All 916 external sources matched the independently replayed Bombieri–Vinogradov closure.

On November 29, 2026, the live DeepMind statement matched the pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The issue and PR formalize prime values of the full sequence. Searches of Open Math Agents and 22,470 Left to Solve records found no matching prime-input support criterion. Earlier notebook results give an integer-input positivity theorem, prime-power tests, and the prime-input probability law used here. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Integer indices](https://github.com/vincentkoc/solved-conjectures/pull/390) · [Prime-power tests](https://github.com/vincentkoc/solved-conjectures/pull/527)

Codex assisted with the formalization.
