# One third of primes are excluded from both Hosoya diagonals by two divisor tests

Exactly one third of primes satisfy at least one of two explicit tests that prevent them from dividing any term on either Hosoya diagonal. The two tests are independent in ordinary relative prime density. In particular, for each real $c<1/3$, the fraction of primes $p\le X$ missing both diagonals eventually exceeds $c$. [Ordinary density theorems](HosoyaJointNaturalDensity.lean.in) · [Divisor implications](HosoyaJointExclusionCounts.lean)

For a prime $p$, the cubic test $E$ asks whether $x^3-3x+3=0$ has a solution modulo $p$ while $11y^3-33y-27=0$ has none. The quadratic test $Q$ asks whether $-1$ is a square modulo $p$ while $11$ is a nonsquare. Quadratic reciprocity identifies $Q$ exactly with the residues $13,17,21,29,41$ modulo 44, including the checks at 2 and 11. The denominator in each cell below is the number of all primes through the endpoint. [Cubic exclusion](CubicExclusionDensity.md) · [Five excluded residue classes](ExcludedPrimeDivisors.md)

| Cubic test | Quadratic test | Limiting fraction | Count through 100,000 |
| --- | --- | ---: | ---: |
| passes | passes | $1/36$ | 275 |
| passes | fails | $1/12$ | 780 |
| fails | passes | $2/9$ | 2,128 |
| fails | fails | $2/3$ | 6,409 |

The finite counts give 3,183 excluded primes among 9,592. They use roots of the defining polynomials over the prime fields and the five residue classes. The theorem counts every prime, including the finite set at which the polynomial models can degenerate.

## Why the tests are independent

Let $L$ be the degree-18 joint splitting field of the two monic cubic models. The discriminant gives a copy of $\mathbb Q(\sqrt{-15})$ inside $L$. Its index is nine. If a nonzero element $a$ of this quadratic field becomes a square $z^2$ in $L$, then $a^9=N(z)^2$, so $a=(N(z)/a^4)^2$ already in the quadratic field. Comparing coordinates there shows that a rational $q$ becomes a square in $L$ exactly when $q$ or $q/(-15)$ is a rational square. [Square-class theorem](HosoyaRationalSquareClasses.lean) · [Cubic splitting fields](CubicSplittingFields.md)

It follows that $-1,11,-11$ are nonsquares in $L$. Adjoining $i$ and $\sqrt{11}$ raises the degree over the rationals to 72. Over each of the 18 automorphisms of $L$ there are four distinct lifts, one for each choice of signs on these two square roots. Two cubic automorphisms pass $E$, and exactly one sign choice fixes $i$ and moves $\sqrt{11}$. This gives the four cell counts $2,6,16,48$ out of 72. The joint root-count theorem transfers this table to a prime mean for any real statistic of the two test outcomes. The degree-one prime ideal theorem gives the ordinary count with denominator $\pi(X)$. [Lifts and their signs](HosoyaIndependentRootSigns.lean) · [Joint prime mean](HosoyaJointRootCounts.lean) · [Prime ideal theorem adapter](../../erdos/478/Erdos478NaturalDensity.lean.in)

## Relation to the prime-values problem

The DeepMind declaration asks whether the upper sequence $U_n=2F_n+F_{n+2}$ takes infinitely many distinct prime values. The lower sequence at index $n+2$ is $2F_{n+2}+F_n$. The union gives an unconditional lower bound for primes missing all terms of both sequences. The exact density of that larger set and the infinitude of prime values do not follow. Moree and Stevenhagen computed a density for the full prime-divisor set of the recurrence starting at $3,1$ under GRH. Its tail starts with $1,4$ and equals $U_n$. [Canonical Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253)

## Replay and scope

The declarations are in `Arxiv.«2211.10788».JointExclusion`. The core `joint_mean` accepts any notebook prime average. The ordinary count declarations in `HosoyaJointExclusionCounts` take an explicit degree-one prime ideal theorem. The separate `ordinary_joint_law`, `union_density`, `intersection_density` and `eventually_missing` specialize them using the checked Tau Ceti port. The source pins are Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. The port's 197-module closure has digest `0fe69072de0e3e61a7eea4f6b1227303ad902bf5d6931b55c67f7c663fc99fbd`. [Pinned analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Analytic replay and provenance](../../erdos/478/FactorialDeficitDensity.md)

A clean build and independent kernel replay covered all 51 notebook modules, including the analytic adapter and the ordinary specialization. All 20 new theorem axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

For the core, run the focused replay on `HosoyaJointExclusionCounts`. For the ordinary specialization set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the port's `lean` directory. From the notebook root run the following commands. [Notebook replay](../../README.md#replay)

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaJointNaturalDensity.lean"; do
  cp "$input.in" "$input"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaJointNaturalDensity
' sh "$PORT_LEAN" "$snapshot")
```

DeepMind and Open Math Agents issue and PR searches and 14,080 Left to Solve solved records returned no matching formalization of this joint density. Codex assisted with the Lean proofs. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA search](https://github.com/lefttosolve2/open-math-agents/issues?q=Hosoya+density) · [LTS records](https://lefttosolve.com/api/solved?source=deepmind)
