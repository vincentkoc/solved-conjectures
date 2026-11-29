# Even radical degrees for the Lucas–Fibonacci prime-divisor tests

Put $K=\mathbb Q(\sqrt5)$, $\varphi=(1+\sqrt5)/2$, $A=\varphi-2$ and $B=(10+7\varphi)/11$. Let $n=2m>0$. For a finite abelian extension $E/\mathbb Q$ containing $K$ and a primitive $n$th root of unity, there is an exact power test:
$$
A^iB^j\in E^{\times n}
\quad\Longleftrightarrow\quad
i=mu,\qquad j=mv,\qquad (-1)^u11^v\in E^{\times 2}
\quad\text{for some }u,v\ge0.
$$
This includes every even level and every nonnegative exponent pair. At odd levels the notebook's earlier theorem has $n\mid i$ and $n\mid j$. The even-level proof uses abelianness over the rational field. [Square-class criterion](HosoyaEvenSquareClassCriterion.lean) · [Previous odd-level theorem](OddRadicalDegrees.md)

If $44\mid n$, the splitting field of $(X^n-A)(X^n-B)$ over $E$ has relative degree **$m^2$**. The same formula holds whenever both $A$ and $B$ have square roots in $E$. For $220\mid n$, the rational cyclotomic field $\mathbb Q(\zeta_n)$ supplies the base and contains $K$. For either embedding of $K$ the absolute degree of the resulting field is $\varphi(n)m^2$, where $\varphi(n)$ is Euler's totient. [Relative degree](HosoyaEvenRadicalDegree.lean) · [Rational cyclotomic base and absolute degree](HosoyaEvenCyclotomicDegree.lean)

## Descent at the two real places

For a real subfield $F$ of a finite rational abelian extension $E$, suppose $z^n=a\in F$ and $n>0$. The product $z\bar z$ lies in $F$. Its image under every rational conjugate of $F$ is nonnegative, and its $n$th power is $a^2$. Indeed, after extending an automorphism to $E$, commutation with complex conjugation makes the image a complex absolute square. Every automorphism over $F$ fixes it by uniqueness of a nonnegative real $n$th root. [Positive descent](HosoyaAbelianPositiveDescent.lean)

Applying descent to $A^iB^j$ and taking the valuation at a place over 11 gives $m\mid j$. Write $j=mk$. Dividing the descended element by $B^k$ preserves its sign at both real places since $B=(3+\varphi)^2/11$. At the positive embedding the source relation and primitivity of the golden unit give $m\mid2i$. If $2i/m$ were odd, the conjugate of the resulting golden-unit power would be negative, contradicting the other sign. This proves $m\mid i$ even before making any assumption about square roots in $E$. Roots of unity then reduce the remaining condition to the two rational square classes. [Half exponents](HosoyaEvenPowerRelations.lean) · [Place over 11](HosoyaElevenAdicRatio.lean)

For $44\mid n$, a fourth root of unity supplies a square root of $-1$. If $v$ has order 11 and $h=v+v^3+v^4+v^5+v^9$, then $h^2+h+3=0$ and $(2h+1)^2=-11$. The two cyclotomic radicals yield square roots of $A$ and $B$. Choosing $n$th roots of $A$ and $B$ now gives two independent translations of order $m$. Their relative splitting field has degree $m^2$. [Cyclotomic squares](HosoyaCyclotomicRadicalSquares.lean) · [Translation-degree theorem](HosoyaIndependentRadicalTranslations.lean)

## Comparison with the paper and the prime-values question

Moree and Stevenhagen study the sequence beginning $3,1,4,5,9,\ldots$. Its tail is the upper diagonal $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. Their quotients satisfy $r=A^{-1}$ and $q=(AB)^{-1}$. Thus a power of $r^i q^j$ uses the exponents $i+j,j$ in the test above. The Lean proof also gives the relative degree for the pair $r,q$ itself. Lemma 4.1 of their paper gives the field degrees for general unequal radical exponents. The absolute formula above is its case $F_{n,1}$ at $220\mid n$. It is a formalization of that published degree. The calculation supplies field data for the prime-divisor tests; it gives no new density of divisor primes. The pinned DeepMind question asks whether infinitely many primes equal entire upper values and remains open. [Paper-coordinate proof](HosoyaLagariasEvenFields.lean) · [Moree and Stevenhagen, Lemma 4.1](https://arxiv.org/pdf/math/9912253#page=7) · [Divisor criterion](HosoyaDicksonPrimeSupport.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Pinned upper prime-values predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Verification

For every one of the 5,168 primes $p\le6{,}000{,}000$ with $p\equiv1\bmod220$, an independent finite-field calculation constructed a primitive 220th root and the corresponding embedding of $\varphi$. It computed the two Kummer translations as discrete logarithms of $A^{(p-1)/n}$ and $B^{(p-1)/n}$ among the $n$th roots of unity. At $n=44$ it observed all 484 even translation pairs, the last by $p=2{,}906{,}861$. At $n=220$ it observed 4,198 of the 12,100 pairs. At both levels the two paper-coordinate translations agreed with the predicted change of exponents at every prime.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 62 proof modules and a separate named-audit module from frozen sources. All 63 modules passed independent kernel replay. The 214 axiom reports covered all 16 new named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The pinned and live DeepMind declaration shared blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of open and closed DeepMind and Open Math Agents issues and pull requests found the prime-values statement work and no matching even-radical degree computation. The earlier personal fifth-power result treats odd radical order. None of 24,392 Left to Solve records matched the canonical declaration or Hosoya terms. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Fifth-power result](https://github.com/vincentkoc/solved-conjectures/pull/558) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaLagariasEvenFields)
~~~

Codex assisted with the formalization.
