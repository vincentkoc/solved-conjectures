# Odd radical degrees for the Hosoya divisor tests

Let $K=\mathbb Q(\sqrt5)$, $\varphi=(1+\sqrt5)/2$, $A=\varphi-2$ and $B=(10+7\varphi)/11$. For every odd positive integer $n$, the splitting field of $(X^n-A)(X^n-B)$ over $K(\zeta_n)$ has relative degree **$n^2$**. The same degree holds over every finite abelian extension of $K$ containing a primitive $n$th root of unity. This includes mixed levels, for example $n=15$, without separate prime-by-prime hypotheses. [Degree theorems](HosoyaOddRadicalDegree.lean)

Moree and Stevenhagen compute the absolute degree of $F_{i,j}=K(\zeta_{ij},r^{1/(ij)},q^{1/i})$ for the Lagarias sequence. Their $r=-\varphi^2$ and $q=(1-3\varphi)^2/(-11)$ satisfy $Ar=1$ and $Bq=r$. Thus either pair of radicals generates the other over $K(\zeta_n)$ when $i=n,j=1$. The theorem above formalizes the relative degree in that odd case. The same identities identify $A,B$ with the notebook's source and target torus values at $2\varphi-1$. [Moree and Stevenhagen, Lemma 4.1](https://arxiv.org/pdf/math/9912253#page=7) · [Checked coordinates](HosoyaRadicalTorusIdentification.lean)

## Why the two radicals are independent

* At the place over 11 where $\varphi$ reduces to 4, the valuations of $A$ and $B$ are 0 and $-1$. Hence $A^i B^j=z^n$ implies $n\mid j$. After cancelling the target, use $A=-\varphi^{-2}$. The unit $\varphi$ has no proper root in $K$. A putative positive root of degree greater than one would have norm $-1$ and have integral trace strictly between 0 and 1. Bézout then gives the full exponent condition. For all $n\ge1$ and nonnegative $i,j$, an $n$th root in $K$ exists exactly when $n\mid j$, $n\mid 2i$, and even $n$ implies even $i$. At $n=4$, $A^2$ already has a fourth root in $K$. [Valuation at 11](HosoyaElevenAdicRatio.lean) · [Unit exponents](HosoyaGoldenUnitExponents.lean) · [Exact criterion](HosoyaQuadraticPowerRelations.lean)
* Over a real-embeddable field, if an element has an odd $n$th root $z$ in a finite abelian extension, it has one in the base. Complex conjugation commutes with the Galois group. The conjugates of $z\bar z$ are real with the same $n$th power, so $z\bar z$ lies in the base. Its $n$th power is the square of the original element, and $n$ is odd. For $A^iB^j$ this leaves exactly the relations with $n\mid i$ and $n\mid j$. [Descent](HosoyaAbelianOddPowerDescent.lean) · [Power classes after base change](HosoyaAbelianRadicalClasses.lean)
* Choose roots $u^n=A$ and $v^n=B$. Sending $u,v$ to root-of-unity multiples defines two Galois characters. The $n^2$ monomials in these characters with exponents below $n$ are distinct by the power-class criterion. Linear independence of distinct characters forces the joint image to have size at least $n^2$, hence to equal $\mu_n^2$. Since $u,v$ generate the splitting field, the action is faithful. [Independent translations](HosoyaIndependentRadicalTranslations.lean)

## Scope and replay

The pinned DeepMind predicate asks whether infinitely many primes occur as entire upper-diagonal values $2F_m+F_{m+2}$. This field calculation supplies an input to finite-level divisor tests. Prime densities and the infinitude of prime values require further arguments. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Earlier fifth-power density](JointFifthPowerTower.md)

Run from the notebook against the pinned Lean 4.33.1 checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaOddRadicalDegree HosoyaRadicalTorusIdentification)
```

Lean 4.33.1 rebuilt and independently kernel-checked all 55 notebook modules in the combined closure. All 282 transitive Formal Conjectures sources matched the pinned commit byte for byte. The 15 named axiom reports in the eight new proofs used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
