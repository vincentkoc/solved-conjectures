# The exact density of the Hosoya fifth-power tower

The Dickson tests at degrees $5,25,125,\ldots$ exclude a set of relative natural density $5/124$ among rational primes. Every excluded prime misses every term of both Hosoya diagonals as a divisor. Through the first $r$ degrees the density is $(5/124)(1-125^{-r})$. In particular the degrees above five add $1/3100$ to the degree-five density $1/25$. Relative density here uses the number of primes through $X$ as the denominator. [Ordinary prime counts](HosoyaFifthTowerOrdinary.lean.in) · [Degree-five result](QuinticExclusionDensity.md) · [Divisor criterion](DicksonPrimeSupport.md)

## First failure

Write $D_n$ for the parameter-one Dickson polynomial. At degree $n=5^k$ the test excludes $p$ when $D_n(x)=-3$ has a solution in $\mathbb F_p$ and $11D_n(y)=27$ has none. For an exclusion to be new at $k$, the target must still have a preimage at $5^{k-1}$. Dickson composition makes these first failures disjoint. For every $k\ge1$ their relative density is $1/(25\cdot125^{k-1})$. The Lean declarations use $e=k-1$. [First-failure predicate](HosoyaFifthTowerFirstFailure.lean) · [Disjoint truncations](HosoyaFifthTowerTruncations.lean) · [Finite and limiting densities](HosoyaFifthTowerDensity.lean)

For $p>11$ a first failure at degree $n$ requires $n\mid p-1$. The Dickson period first gives $n\mid p-1$ or $n\mid p+1$. In the latter case $p\equiv-1\bmod5$, so $5$ is a square in $\mathbb F_p$. The element $(27+7\sqrt5)/22$ then has trace $27/11$ and lies in the multiplicative group of order $p-1$, coprime to five. It has roots at every fifth-power level, giving target preimages. [Congruence proof](HosoyaFifthTowerFirstFailure.lean)

At the prime 183301 the degree-five source and target each have five roots. The degree-25 source has 25 roots and the target has zero. These counts were checked by evaluating $D_5(x)=x^5-5x^3+5x$ and then $D_5(D_5(x))$ on all residues.

## Counting the shifts

Take a finite normal field containing a primitive $n$th root $z$ and both chosen $n$th radicals for the two traces. Each automorphism fixing $z$ acts on the radicals by a pair of shifts in $(\mathbb Z/n\mathbb Z)^2$. The two independent translations known at level five still occur in the commutator subgroup. Indeed an automorphism inverting the fifth root preserves both torus values and conjugates a translation to its negative. Commuting with this automorphism multiplies the translation by $-2$, a unit modulo five. At higher levels two lifts of a basis have determinant nonzero modulo five, hence invertible modulo $n$. This proves surjectivity at every level even on the commutator subgroup. [Commutators and lifting](HosoyaFifthTowerTranslations.lean) · [Higher radical action](HosoyaFifthTowerRadicals.lean) · [Normal field for each level](HosoyaFifthTowerFields.lean)

On the subgroup fixing $z$, a degree-$d$ trace root for $d\mid n$ is fixed precisely when $d$ divides the corresponding shift. The first failure requires a zero source shift and one of the four nonzero target shifts divisible by $n/5$. The subgroup has index $\varphi(n)$, so the density is $4/(n^2\varphi(n))$. Summing this geometric progression gives $5/124$. The ordinary-prime specialization uses the notebook’s finite-field root-count average and its convergence theorem for a tower at a fixed auxiliary prime. [Fixed roots](HosoyaFifthTowerTraceCounts.lean) · [Prime and Galois tests](HosoyaFifthTowerObservable.lean) · [Group count](HosoyaFifthTowerGroupMean.lean) · [Earlier tower convergence](PrimaryTowerDensity.md)

## Scope and replay

DeepMind asks whether infinitely many distinct primes occur as **values** of the upper diagonal $2F_n+F_{n+2}$, $n\ge0$. The density here concerns a specific set of excluded divisors. Prime-value infinitude remains open. Moree and Stevenhagen’s Lemma 4.1 computes the corresponding Kummer degrees for the Lagarias recurrence. Their paper calculates its full prime-divisor density under GRH. The fifth-power law here is unconditional and uses a formal proof of the two-radical action. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen, §§3–4](https://arxiv.org/pdf/math/9912253)

The pinned and live DeepMind declarations have the same source blob. The issue and merged PR formalize the prime-values question. Open Math Agents and Left to Solve were searched for matching formalizations. The earlier four-test union includes degrees two, three, four and five. Its density $347/900$ is a separate result. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Four-test result](https://github.com/vincentkoc/solved-conjectures/pull/548)

The core target is `HosoyaFifthTowerDensity`. The ordinary target uses the Tau Ceti port at `bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a` and PrimeNumberTheoremAnd at `55270df807213fc3584523d09e0311d7dc073ff5`, both on Lean 4.33.1. [Tau Ceti source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Progression prime number theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

Follow the earlier replay through its snapshot and path setup, including the two existing `.lean.in` copies. Then run these commands from the notebook root. [Environment and snapshot setup](PrimaryTowerDensity.md#scope-and-replay)

```sh
ordinary="$snapshot/research/arxiv/2211.10788/HosoyaFifthTowerOrdinary.lean"
cp "$ordinary.in" "$ordinary"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaFifthTowerOrdinary
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
```

Lean 4.33.1 independently rebuilt and kernel-checked the 102 notebook modules in the ordinary theorem’s dependency closure. All 283 transitive Formal Conjectures sources matched the pin byte for byte. The external inputs reused the audited 197 Tau Ceti sources and 15 PrimeNumberTheoremAnd and Architect modules. The 26 named axiom reports in the new proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
