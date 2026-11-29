# The quartic correction to the Hosoya divisor density

For all sufficiently large $X$, more than 41% of the primes up to $X$ divide no term of either sequence $2F_n+F_{n+2}$ and $2F_{n+2}+F_n$, with $n\ge0$. Six auxiliary primes suffice for 41%. Letting the finite set of auxiliary primes grow gives an unconditional lower relative density of
$$
1-\frac{452299}{448460}S_{\rm St}\ \approx\ 0.41910958,
\qquad
S_{\rm St}=\prod_{\ell\ {\rm prime}}\left(1-\frac{\ell}{\ell^3-1}\right).
$$
The theorem states that the share eventually exceeds every real $c$ strictly below this expression. Adding the quartic test improves the earlier lower bound of approximately $0.39517$. [Ordinary prime counts](HosoyaOddQuarticOrdinary.lean.in) · [Product and finite witness](HosoyaOddQuarticProduct.lean) · [Previous quadratic bound](QuadraticOddEulerProduct.md)

## Exact counts for finite sets of towers

Fix a finite set $S$ of odd primes containing 5 and 11. For a rational prime $p$, use the quadratic test that $-1$ is a square and $11$ is a nonsquare modulo $p$. At degree $d$, the Dickson test asks for a solution to $D_d(x)=-3$ and no solution to $11D_d(y)=27$ modulo $p$, with Dickson parameter one. Use this test at $d=4$ and at $d=\ell^e$ for $\ell\in S$, $1\le e\le k$. Each positive test excludes $p$ from the divisors of both sequences. [Finite-field tests](HosoyaQuarticPrimeTests.lean) · [Odd-power criterion](HosoyaPrimaryTowerBounds.lean)

Write $b_\ell=\ell(1-\ell^{-3k})/(\ell^3-1)$ at depth $k\ge1$. Among all rational primes, the relative natural density added by the quartic test after the quadratic and odd-power exclusions is exactly
$$
\frac{(1-2b_5)(1-2b_{11})}{32}
\prod_{\ell\in S\setminus\{5,11\}}(1-b_\ell).
$$
The joint exclusion density is the previous quadratic-and-odd exclusion density plus this term. For $S=\{5,11\}$ at depth one, direct enumeration of 968,000 signed affine states gives 276,720 exclusions from the quadratic and odd tests and 27,370 more from the quartic. Their sum gives density $30409/96800$. [Exact finite-depth law](HosoyaOddQuarticTruncations.lean) · [Chinese remainder factors](HosoyaOddQuarticCRT.lean)

The formula persists for all $e\ge1$ at the fixed finite set $S$, with $b_\ell=\ell/(\ell^3-1)$. The resulting joint exclusion density simplifies to
$$
1-\frac{452299}{627844}\prod_{\ell\in S}(1-b_\ell).
$$
The six primes $3,5,7,11,13,17$ give approximately $0.411453$. For a growing set of odd primes, the missing Euler factor at 2 is $5/7$, which gives the coefficient $452299/448460$ above. This argument bounds the lower density for all missing prime divisors without assuming that this set has a natural density. [Passage to complete towers](HosoyaOddQuarticTowers.lean) · [Euler product calculation](HosoyaOddQuarticProduct.lean)

## Counting the extra quartic roots

In the common splitting field at level $4n$, with $n$ odd and $55\mid n$, choose $i^2=-1$, $u^2=5$, $v^2=11$, $a^2=2+i$, and $b^2=242+77v$. The quartic exclusion outside the quadratic exclusion requires the automorphism to fix $i,u,v,a$ and negate $b$. The three quadratic signs interact with the odd motion. The last two signs each take either value equally often even after the entire odd motion and the three quadratic signs are fixed. [Compatible radicals](HosoyaOddQuarticRadicals.lean) · [Extra event](HosoyaOddQuarticExtra.lean) · [Weighted sign count](HosoyaOddQuarticFiberSigns.lean)

The slopes $2$ and $-1$ realize the needed signs at both 5 and 11. Two commutators reverse the radical signs separately. Their slopes are one, so raising them to the odd power $n$ kills both translations modulo $n$ and preserves the chosen radical flip. This gives the four sign patterns equal weight on every nonempty fibre. Averaging the three positive quadratic signs leaves the weight $(1+\chi_5)(1+\chi_{11})/8$ on the odd motion. The designated pair of remaining signs contributes another factor $1/4$. [Slope witnesses](HosoyaOddQuarticSlopeSigns.lean) · [Commutators](HosoyaOddQuarticCommutators.lean) · [Kernel elements](HosoyaOddQuarticKernel.lean) · [Character average](HosoyaOddQuarticPositiveSigns.lean) · [Prime-root law](HosoyaOddQuarticPrimeLaw.lean)

## Canonical question and sources

Ching, Flórez, Luca, Mukherjee and Saunders ask whether infinitely many primes occur as whole values of the upper diagonal. The pinned Lean declaration asks whether the set of primes $p$ with $p=2F_n+F_{n+2}$ for some natural $n$ is infinite. This question remains open. Moree and Stevenhagen computed the full prime-divisor density of the Lagarias recurrence under GRH. Their work treats the interactions at 2, 5 and 11. The unconditional result here counts explicit obstructions and proves a one-sided bound for missing divisors. [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788#page=2) · [Canonical declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Moree and Stevenhagen, theorem and §4](https://arxiv.org/pdf/math/9912253#page=2) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

## Replay

Set `runner="$PWD/scripts/replay-research"` in the notebook root and run `(cd "$FC" && lake env python3 "$runner" HosoyaOddQuarticTowers HosoyaOddQuarticProduct)` in the pinned Lean 4.33.1 environment.

The ordinary counting theorem uses the two shared analytic adapters in the documented snapshot. Materialize the quartic template there and run the same independent checker with the external source and object paths. [Snapshot setup and package pins](PrimaryTowerDensity.md#scope-and-replay) · [Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)

```sh
ordinary="$snapshot/research/arxiv/2211.10788/HosoyaOddQuarticOrdinary.lean"
cp "$ordinary.in" "$ordinary"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaOddQuarticOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 independently rebuilt and kernel-replayed all 155 notebook modules in the closure. The audit matched 283 pinned Formal Conjectures sources, 197 Tau Ceti modules and 15 PNT+/Architect inputs. All 26 named axiom reports in the 13 proof files used only `propext`, `Classical.choice` and `Quot.sound`. Direct tests on the 298 primes from 13 through 2,000 found 91 quadratic-or-odd exclusions and nine additional quartic exclusions. Every excluded prime missed both full recurrence orbits.

Codex assisted with this formalization.
