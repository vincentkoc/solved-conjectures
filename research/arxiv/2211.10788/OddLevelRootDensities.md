# Ordinary densities of odd-level Hosoya divisor tests

Fix an odd positive integer $n$. For a rational prime $p$, the level-$n$ test excludes $p$ when $D_n(x)=-3$ has a solution in $\mathbb F_p$ and $11D_n(y)=27$ has none. Here $D_n$ is the Dickson polynomial with parameter one. Every excluded prime divides no term on either Hosoya diagonal. Its relative natural density among rational primes is
$$
\frac{1}{\varphi(n)n^2}
\sum_{a\in(\mathbb Z/n\mathbb Z)^\times}h_a(n-h_a),
\qquad h_a=\frac{n}{\gcd(n,1-a)}.
$$
For every odd auxiliary prime $\ell$ this is **$1/\ell^2$**. In particular, level seven excludes $1/49$ of all primes. At the single composite level nine, the six unit multipliers give image sizes $1,9,3,9,3,9$, in residue order. The formula gives $22/243$. The fraction for a union of tests also depends on their overlaps. [Ordinary prime counts](HosoyaOddOrdinaryRootLaw.lean.in) · [Composite formula](HosoyaOddCompositeExclusion.lean) · [Prime levels](HosoyaOddPrimeExclusions.lean)

## Joint root counts

The proof gives the joint distribution of both root counts for the monic integral models. Choose $a$ uniformly in $(\mathbb Z/n\mathbb Z)^\times$ and choose $s,t$ independently and uniformly in $\mathbb Z/n\mathbb Z$. Count the fixed points of $i\mapsto ai+s$ and $i\mapsto ai+t$. The mean of **any** real-valued function of these two counts equals its limiting average over primes. For a given $a$, the image of multiplication by $1-a$ has $h_a$ elements. Exactly $h_a$ source shifts give a fixed point and $n-h_a$ target shifts give none. At prime level only $a=1$ contributes. [Joint root law](HosoyaOddJointRootLaw.lean) · [Integral Dickson models](HosoyaDicksonRootModels.lean)

Let $A=\varphi-2$ and $B=(10+7\varphi)/11$, where $\varphi=(1+\sqrt5)/2$. A rational splitting field contains both radicals $u^n=A$, $v^n=B$ and a primitive $n$th root of unity $z$. Scaling the traces of $uz^i$ and $vz^i$ gives every root of the two models once. A rational automorphism either fixes both $A,B$ or inverts both. On the two root sets it therefore acts with a common multiplier and two shifts. [Normal field](HosoyaOddRadicalNormalFields.lean) · [Torus elements](HosoyaOddTorusCoordinates.lean) · [Trace coordinates](HosoyaOddDicksonRootCoordinates.lean) · [Galois action](HosoyaOddDicksonRootAction.lean)

The odd radical-degree theorem gives all pairs of shifts over $\mathbb Q(\sqrt5,z)$. For each unit $a$, cyclotomic conjugacy provides an automorphism sending $z$ to $z^a$, whose multiplier on the traces is $a$ or $-a$. Complex conjugation over the real quadratic base fixes both torus values and has multiplier $-1$. Composing when needed gives every multiplier, including when $5\mid n$. The prime root-count theorem then transfers the uniform average on this finite group to rational primes. [Full affine image](HosoyaOddFullAffineImage.lean) · [Group of motions](HosoyaOddAffineMotions.lean) · [Odd radical degrees](OddRadicalDegrees.md) · [Root-count transfer](../../erdos/478/Erdos478GaloisObservables.lean)

Moree and Stevenhagen compute the Kummer degrees in their Lemma 4.1 and derive the full prime-divisor density of the Lagarias sequence under GRH. The formula here is unconditional for each **fixed odd level**. The pinned DeepMind declaration asks whether infinitely many primes equal a whole upper-diagonal value $2F_m+F_{m+2}$. That question remains open. [Moree and Stevenhagen](https://arxiv.org/pdf/math/9912253#page=7) · [Pinned prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

## Replay

The algebraic core uses Lean 4.33.1 and the pinned mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The ordinary-density declaration additionally uses the notebook's Tau Ceti adapter. Its 197 external source modules have closure digest `0fe69072de0e3e61a7eea4f6b1227303ad902bf5d6931b55c67f7c663fc99fbd`. [Pinned Tau Ceti port](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Analytic adapter and provenance](../../erdos/478/FactorialDeficitDensity.md)

Run the core from the notebook with `FC` set to the pinned Formal Conjectures checkout.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaOddCompositeExclusion)
```

For the ordinary-density theorem, set `PORT_LEAN` to the pinned port's `lean` directory and run from the notebook root.

```sh
(cd "$PORT_LEAN" && lake build TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
for input in "$snapshot/research/erdos/478/Erdos478NaturalDensity.lean" \
  "$snapshot/research/arxiv/2211.10788/HosoyaOddOrdinaryRootLaw.lean"; do
  cp "$input.in" "$input"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaOddOrdinaryRootLaw
' sh "$PORT_LEAN" "$snapshot")
```

Lean 4.33.1 rebuilt and independently kernel-checked all 72 notebook modules in the ordinary theorem’s closure. All 282 transitive Formal Conjectures sources matched the pin byte for byte. Each of the 17 named axiom reports in the ten new proof files used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with this formalization.
