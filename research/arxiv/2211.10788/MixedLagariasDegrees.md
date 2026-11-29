# Degrees of all mixed Hosoya divisor fields

Let $i,j$ be positive integers, put $n=ij$, and write $K=\mathbb Q(\sqrt5)$, $\varphi=(1+\sqrt5)/2$, $r=-\varphi^2$ and $q=(1-3\varphi)^2/(-11)$. Over $E=K(\zeta_n)$, form $F_{i,j}=E(r^{1/n},q^{1/i})$. Set
$$c=(1+[4\mid n])(1+[2\mid i\text{ and }11\mid n]).$$
Then
$$[F_{i,j}:E]\,c=i^2j,\qquad [F_{i,j}:\mathbb Q]\,c(1+[5\mid n])=2\phi(n)i^2j,$$
where $\phi$ is Euler's totient. The Lean theorem covers every positive pair, including $i=1$, $j=1$, and odd $i$ with $22\mid n$. This formalizes the full field-degree formula in Lemma 4.1 of Moree and Stevenhagen. The degree calculation is unconditional. [Theorem in paper coordinates](HosoyaAllMixedLagariasDegrees.lean) · [Moree and Stevenhagen, Lemma 4.1](https://arxiv.org/pdf/math/9912253#page=7) · [Equal-order case](EvenConductorDegrees.md)

The Kummer relation count uses a rectangular grid with $n$ choices in the first coordinate and $i$ in the second. Embedding the second radical into the $n$th-power calculation multiplies its exponent by $j$. The two character sums give the relative degree times the number of relations as $ni$. At even $n$, a relation must be at a pair $(u,v)$ with $2u=na$ and $2v=ib$ for $a,b\in\{0,1\}$. For odd $i$ this forces $b=0$. For even $i$, the square tests over $E$ determine which of the four pairs contribute. This is where the factor at 11 acquires its dependence on $i$. At odd $n$ the identity is the only relation. [Rectangular count](HosoyaMixedParityRectangle.lean) · [Odd and even relations](HosoyaMixedRelationCounts.lean) · [Cyclotomic specialization](HosoyaMixedConductorDegrees.lean)

The formal calculation first uses $A=\varphi-2$ and $B=(10+7\varphi)/11$. If $\alpha^n=A$ and $\beta^i=B$, then $\alpha^{-1}$ and $(\alpha^j\beta)^{-1}$ supply the radicals of $r=A^{-1}$ and $q=(AB)^{-1}$. The converse recovers both generators. This identifies the splitting fields up to base-field isomorphism and preserves the exact relative degree. [Change of generators](HosoyaReciprocalRadicalDegrees.lean) · [Kummer degree identity](HosoyaKummerDegreeIdentity.lean)

The upstream declaration asks whether infinitely many primes equal $F_s+L_{s+1}$. Moree and Stevenhagen use these fields to study primes dividing terms of that sequence. Prime-value infinitude remains open. [Pinned prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Verification

A separate finite-field computation tested 212,606 prime/level pairs over 17 choices of $(i,j)$, using primes up to 2,500,000 that split in the golden cyclotomic phase by the congruence $p\equiv1\bmod\operatorname{lcm}(5,n)$ and omitting 11. At every tested level the observed translations filled the predicted group. Both radical-coordinate identities were checked at every sample.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 80 proof modules and a separate named-audit module from frozen sources. All 81 passed independent kernel replay. The 243 axiom reports covered all 11 newly audited declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) and [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) remain the matching upstream items. Its pinned and live blobs agreed at `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of the 24,517-entry LTS registry and Open Math Agents returned no matching mixed-degree theorem. The personal notebook had already treated [quadratic radical relations](https://github.com/vincentkoc/solved-conjectures/pull/753) and [equal even exponents](https://github.com/vincentkoc/solved-conjectures/pull/759).

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaAllMixedLagariasDegrees)
~~~

Codex assisted with the formalization.
