# Quadratic and odd-power exclusions for Hosoya divisors

More than 39% of primes up to $X$ divide neither $2F_n+F_{n+2}$ nor $2F_{n+2}+F_n$ for any $n\ge0$, once $X$ is sufficiently large. The first nine odd primes already give this bound. Allowing all odd auxiliary primes gives the unconditional lower relative density
$$
1-\frac{235469}{224230}\,S_{\rm St}\ \approx\ 0.39517,
\qquad
S_{\rm St}=\prod_{\ell\ {\rm prime}}\left(1-\frac{\ell}{\ell^3-1}\right).
$$
The Lean theorem states that the observed share eventually exceeds each real number strictly below this bound. The exact density of primes missing both diagonals is a separate question. [Ordinary counting theorems](HosoyaOddQuadraticOrdinary.lean.in) · [Finite witness and product limit](HosoyaOddQuadraticProduct.lean)

## Which primes are counted

Fix a finite set $S$ of odd primes. A rational prime $p$ is excluded if $-1$ is a square and $11$ is a nonsquare in $\mathbb F_p$, or if some $\ell\in S$ and $e\ge1$ satisfy both tests below, with $n=\ell^e$.

- The Dickson equation $D_n(x)=-3$ has a solution in $\mathbb F_p$.
- The equation $11D_n(y)=27$ has no solution there.

The Dickson parameter is one. Each exclusion implies that $p$ divides no term of either diagonal. The initial value $3$ in the lower diagonal also causes no exception, since it divides the upper value $9$. [Dickson test](HosoyaPrimaryTowerBounds.lean) · [Quadratic obstruction](HosoyaJointExclusionCounts.lean)

Write $b_\ell=\ell/(\ell^3-1)$ if $\ell\in S$, and $b_\ell=0$ otherwise. The relative natural density of primes **surviving** this finite set of towers and the quadratic test is exactly
$$
\frac{3(1-b_5)(1-b_{11})+b_5 b_{11}}{4}
\prod_{\ell\in S\setminus\{5,11\}}(1-b_\ell).
$$
Testing only the first $k\ge1$ powers gives the same formula with each $b_\ell$ multiplied by $1-\ell^{-3k}$. The term $b_5b_{11}/4$ explains why multiplying the separate survival proportions can fail. For $S=\{5,11\}$ at depth one, it increases the survival density by $1/12100$, giving exclusion density $3459/12100$. [Truncated law](HosoyaOddQuadraticTruncations.lean) · [All powers](HosoyaOddQuadraticTowers.lean) · [Factorization](HosoyaOddQuadraticProduct.lean)

## Why 5 and 11 occur

The quadratic Gauss periods at 5 and 11 square to $5$ and $-11$. In the odd-level affine Galois action, the action on $\sqrt{-11}$ is the product of the two quadratic characters of the common affine slope. The sign on $i$ remains independent of the odd motion. Averaging over this sign gives $(3\,\mathbb E[F]+\mathbb E[\chi_5\chi_{11}F])/4$ for a survival indicator $F$. [Gauss periods](HosoyaQuadraticPeriods.lean) · [Slope characters](HosoyaOddCyclotomicCharacters.lean) · [Independent sign](HosoyaOddImaginarySign.lean) · [Quadratic root tests](HosoyaOddQuadraticForms.lean) · [Joint Frobenius law](HosoyaOddQuadraticFrobenius.lean) · [Sign average](HosoyaOddQuadraticMean.lean)

At a prime $\ell$, a failed test requires slope one modulo $\ell$. The local quadratic character then equals $+1$. Its average over all motions is zero, so its average times survival is $-b_\ell$. The Chinese remainder theorem multiplies these local means. Passing from finite depth to all powers uses the already controlled tail of the odd towers. Once both exceptional primes belong to $S$, the survival formula is $235469/313922$ times the ordinary odd-primary survival product. Taking finite sets large enough gives the stated one-sided bound. [Character-weighted survival](HosoyaOddWeightedSurvival.lean) · [Chinese remainder calculation](HosoyaOddQuadraticCRT.lean) · [Odd-primary Euler products](OddPrimaryEulerProducts.md)

Moree and Stevenhagen analyzed the prime divisors of the Lagarias recurrence under GRH, including the interactions at 2, 5 and 11. Their full density theorem and the unconditional finite-test counts here have different hypotheses and events. The pinned DeepMind question asks whether infinitely many distinct primes occur as whole values of $2F_n+F_{n+2}$. It remains open. [Moree and Stevenhagen, `4](https://arxiv.org/pdf/math/9912253#page=7) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788#page=2) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

## Replay

From the notebook root, set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" HosoyaOddQuadraticTowers HosoyaOddQuadraticProduct)` in the pinned Lean 4.33.1 environment.

For the ordinary counting theorem, use the documented external source and object paths and the two shared templates. In that snapshot materialize `HosoyaOddQuadraticOrdinary.lean.in`, then invoke the runner on `HosoyaOddQuadraticOrdinary`. [Analytic packages and snapshot setup](PrimaryTowerDensity.md#scope-and-replay) · [Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)

```sh
ordinary="$snapshot/research/arxiv/2211.10788/HosoyaOddQuadraticOrdinary.lean"
cp "$ordinary.in" "$ordinary"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaOddQuadraticOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 independently rebuilt and kernel-replayed all 142 notebook modules in the ordinary theorem’s closure. The 283 transitive Formal Conjectures sources matched the pin. External inputs matched the audited 197-module Tau Ceti closure and 15 PrimeNumberTheoremAnd and Architect modules. All 27 named axiom reports in the 13 proof files contain only `propext`, `Classical.choice` and `Quot.sound`. Direct enumeration of the 242,000 signed affine motions modulo 55 gave 69,180 exclusions when both depth-one tests are active.

Codex assisted with this formalization.
