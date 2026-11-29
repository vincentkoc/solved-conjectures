# Exact degrees of the even Hosoya divisor fields

Let $K=\mathbb Q(\sqrt 5)$, $\varphi=(1+\sqrt5)/2$, $r=-\varphi^2$, and $q=(1-3\varphi)^2/(-11)$. For an even positive integer $n$, let $P=K(\zeta_n)$ and $L=P(r^{1/n},q^{1/n})$. Define $c_d(n)=2$ if $d\mid n$ and $c_d(n)=1$ otherwise. Then
$$
 [L:P]c_4(n)c_{11}(n)=n^2,\qquad
 [L:\mathbb Q]c_4(n)c_5(n)c_{11}(n)=2\varphi(n)n^2 ,
$$
where $\varphi(n)$ denotes Euler's totient. Every even $n$ is included. These are the relative and absolute degrees for $F_{n,1}$ in Moree and Stevenhagen's Lemma 4.1. Their lemma also covers two unequal radical orders. The Lean result treats equal orders. [Published formula](https://arxiv.org/pdf/math/9912253#page=7) · [Golden phase](HosoyaGoldenPhaseDegree.lean) · [Paper-coordinate field](HosoyaLagariasEvenConductorDegree.lean) · [Earlier case at multiples of 44](EvenRadicalDegrees.md)

## Degree over an arbitrary abelian base

Write $A=\varphi-2$ and $B=(10+7\varphi)/11$. Over a finite rational abelian field $E$ containing $K$ and $\mu_n$, the degree of the pair of $n$th roots of $A,B$ equals $n^2/s_E$, where
$$
 s_E=1+[{-1}\in E^{\times2}]+[11\in E^{\times2}]+[{-11}\in E^{\times2}].
$$
Equivalently, at $n=2m$, this degree equals $m^2$ times the degree for the two square roots. The identities $r=A^{-1}$ and $q=(AB)^{-1}$ preserve the splitting degree because each pair of chosen radicals supplies the other pair. [Arbitrary base](HosoyaAllEvenDegreeFormula.lean) · [Reciprocal generators](HosoyaReciprocalRadicalDegrees.lean) · [Square-class count](HosoyaEvenSquareRelationCount.lean)

The degree calculation starts with a pair of nonzero elements $a,b$ in any characteristic-zero field containing $\mu_n$. Its Galois group acts on chosen roots by translations $u_g,v_g$. Sum $u_g^i v_g^j$ over all automorphisms and all $0\le i,j<n$. Summing the exponents first gives $n^2$ from the identity alone. Summing the automorphisms first contributes the group order for each pair with $a^ib^j\in E^{\times n}$ and zero for every other pair. This proves the exact degree-times-relation-count identity. At even Hosoya levels only four exponent pairs can contribute by the earlier half-exponent criterion. [Double sum](HosoyaRadicalCharacterCount.lean) · [Galois descent](HosoyaRadicalGaloisCharacters.lean) · [Kummer identity](HosoyaKummerDegreeIdentity.lean)

## The conductors 4, 5 and 11

The field $K(\zeta_n)$ embeds in $\mathbb Q(\zeta_{5n})$. When $4\nmid n$, an automorphism fixing that field inside the conductor $220n$ reverses the fourth root of unity and fixes the quadratic Gauss period whose square is $-11$. When $11\nmid n$, another fixes the fourth root and reverses that period. The two obstructions and the explicit roots at the required conductors characterize all three squares. A separate sign at conductor 5 accounts for the degree of the golden phase itself. [Cyclotomic exponents](HosoyaEvenConductorExponents.lean) · [Signs and square obstructions](HosoyaEvenQuadraticSigns.lean) · [Missing roots](HosoyaEvenMissingSquares.lean) · [Three square classes](HosoyaEvenConductorSquares.lean) · [Conductor 5](HosoyaGoldenConductorFive.lean)

The upstream conjecture asks for infinitely many primes equal to entire values $F_n+L_{n+1}$. The fields here belong to tests for divisors of those values. The prime-values conjecture remains open. [Ching et al.](https://arxiv.org/abs/2211.10788) · [Pinned prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Verification

An independent finite-field calculation used all primes up to 2,500,000 congruent to one modulo $\operatorname{lcm}(5,n)$, omitting 11. At $n=2,4,6,10,14,22,28$ it observed every translation pair counted by the formula. It observed 482 of 484 at $n=44$ and 1,429 of 2,178 at $n=66$. Every observed translation satisfied the predicted parity restrictions.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 79 proof modules and a separate named-audit module from frozen sources. All 80 passed independent kernel replay. The 253 axiom reports covered all 28 newly audited declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

Live and pinned DeepMind source blob `5d698657ce6cc0bce098641722c9db16e9a70ab7` agreed. The DeepMind search returned [issue 8155](https://github.com/google-deepmind/formal-conjectures/issues/8155) and [PR 8156](https://github.com/google-deepmind/formal-conjectures/pull/8156). Left to Solve listed 24,456 DeepMind entries with no matching target. Open Math Agents returned no matching conductor result. The related notebook results are [PR 603](https://github.com/vincentkoc/solved-conjectures/pull/603) and [PR 493](https://github.com/vincentkoc/solved-conjectures/pull/493).

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaLagariasEvenConductorDegree)
~~~

Codex assisted with the formalization.
