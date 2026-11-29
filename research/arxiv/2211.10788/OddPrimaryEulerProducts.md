# Odd-primary Euler products for Hosoya divisors

Fix a finite set $S$ of odd primes. For a rational prime $p$, the level-$n$ test excludes $p$ when the Dickson equation $D_n(x)=-3$ has a solution in $\mathbb F_p$ and $11D_n(y)=27$ has none. Here the Dickson parameter is one. Test every positive power of every $\ell\in S$. The relative natural density of rational primes excluded by at least one test is exactly
$$
1-\prod_{\ell\in S}\left(1-\frac{\ell}{\ell^3-1}\right).
$$
The proof is unconditional. Every excluded prime divides no term on either Hosoya diagonal. The Lean predicates use the upper values $2F_n+F_{n+2}$ for $n\ge0$ and the lower values $2F_{n+2}+F_n$ for $n\ge0$. The lower diagonal also has the initial value 3, whose only prime factor already divides the upper value $2F_3+F_5=9$. For example, the powers of three alone exclude $3/26$ of primes. All powers of three and five together exclude $487/3224$. Including seven gives $185713/1102608$. [Ordinary prime densities](HosoyaOddEulerOrdinary.lean.in) · [Divisor obstruction](HosoyaPrimaryTowerBounds.lean)

At one auxiliary prime $\ell$, the first failed test at depth $e+1$ has density $\ell^{-3e-2}$ for $e\ge0$. Testing only the first $r$ powers excludes a proportion
$$
b_\ell(r)=\frac{\ell}{\ell^3-1}(1-\ell^{-3r}).
$$
For a finite odd set $S$ the corresponding proportion is $1-\prod_{\ell\in S}(1-b_\ell(r))$. Taking $r$ to infinity gives the first formula, including when $5$ or $11$ belongs to $S$. [First failures](HosoyaOddPrimaryFirstLoss.lean) · [Truncation at one prime](HosoyaOddPrimaryTruncations.lean) · [Finite products and limits](HosoyaOddEulerValues.lean)

## How the tests interact

At an odd common level $N$, the joint action on the two Dickson root sets has uniform coordinates $a\in(\mathbb Z/N)^\times$ and $s,t\in\mathbb Z/N$. The two affine maps are $i\mapsto ai+s$ and $i\mapsto ai+t$. For every $d\mid N$, raising the radical coordinates to the power $N/d$ gives a layer of degree $d$. Dickson composition carries the trace nodes to the lower layer, so the lower action is the reduction of the **same** $(a,s,t)$ modulo $d$. This identifies the joint prime distribution for any finite collection of divisor degrees, including overlapping ones. [Odd-level action](OddLevelRootDensities.md) · [Reduction to divisors](HosoyaOddDivisorActions.lean) · [Joint root law](HosoyaOddDivisorRootLaw.lean)

Put $q=\ell^{e+1}$. A first failure requires a source fixed point modulo $q$, a target fixed point modulo $\ell^e$, and no target fixed point modulo $q$. If $a\ne1\bmod q$, then $\gcd(1-a,q)$ divides $\ell^e$. A lower-level fixed point then makes the target shift congruent to a multiple of $1-a$ modulo $\ell^e$. Every multiple of $\ell^e$ is itself a multiple of $1-a$ modulo $q$, so the target equation has a solution modulo $q$. Thus first failure requires $a=1\bmod q$ and $s=0\bmod q$. The target shift must be a nonzero element in the kernel of reduction modulo $\ell^e$. There are $\ell-1$ choices among $\varphi(q)q^2$ equally likely motions. Their ratio is $\ell^{-3e-2}$. The Chinese remainder theorem makes the local motions independent across any finite set of distinct odd auxiliary primes. [First lost fixed point](HosoyaOddFirstLossMotions.lean) · [First-loss count](HosoyaOddPrimePowerCounts.lean) · [Chinese remainder decomposition](HosoyaOddCoprimeMotions.lean) · [Local survival](HosoyaOddLocalSurvival.lean) · [Joint survival](HosoyaOddJointTruncations.lean)

## Infinite product and scope

Let $S_{\rm St}=\prod_{\ell\ {\rm prime}}(1-\ell/(\ell^3-1))$ be Stephens' constant. The lower relative density of the primes that divide neither diagonal is at least
$$
1-\prod_{\ell\ {\rm odd\ prime}}\left(1-\frac{\ell}{\ell^3-1}\right)
=1-\frac75 S_{\rm St}.
$$
The Lean statement says that every real number strictly below this bound is eventually exceeded by the observed prime share. For such a number, one finite set of odd auxiliary primes already suffices. Equality for the infinite union would also require control of large auxiliary primes. Moree and Stevenhagen obtain a full prime-divisor density for the Lagarias recurrence under GRH, with a rational correction to Stephens' product. [Infinite product and its factor at two](HosoyaOddInfiniteProduct.lean) · [Moree and Stevenhagen, §4](https://arxiv.org/pdf/math/9912253#page=8)

The pinned DeepMind declaration asks whether infinitely many distinct primes occur as whole values $2F_m+F_{m+2}$. That prime-value question remains open. The exact densities above concern prime divisors and the specified odd-primary tests. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

## Replay

Run the core target from the notebook using Lean 4.33.1 and the pinned Formal Conjectures checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaOddEulerValues HosoyaOddInfiniteProduct)
```

For ordinary prime counts, use the two external packages and the snapshot setup from the earlier tower proof. In that snapshot, materialize the two shared templates and the ordinary Euler adapter. [Pinned analytic packages and path setup](ExactFifthPowerTower.md) · [Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)

```sh
for module in research/erdos/478/Erdos478NaturalDensity \
  research/arxiv/2211.10788/HosoyaTowerOrdinaryDensity \
  research/arxiv/2211.10788/HosoyaOddEulerOrdinary; do
  cp "$snapshot/$module.lean.in" "$snapshot/$module.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaOddEulerOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 rebuilt and independently kernel-checked all 116 notebook modules in the ordinary theorem’s closure. All 283 transitive Formal Conjectures sources matched the pin byte for byte. The external inputs matched the audited 197-module Tau Ceti closure and the independently replayed 15-module PrimeNumberTheoremAnd and Architect closure. The 21 named axiom reports in the twelve proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
