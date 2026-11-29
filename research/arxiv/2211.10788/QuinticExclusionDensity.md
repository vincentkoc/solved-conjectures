# Fifth-degree exclusions for the Hosoya diagonals

The primes $p$ for which $D_5(x)=-3$ has a solution in $\mathbb F_p$ and $11D_5(y)=27$ has none have relative natural density $1/25$. Here $D_5(X)=X^5-5X^3+5X$. Every such prime misses every value on both Hosoya diagonals. The four tests of degrees 2, 3, 4 and 5 together exclude a set of density $13/36+\eta$, where $\eta>0$ is an explicit finite Galois-group proportion. The proof leaves $\eta$ unevaluated. [Ordinary density and lower bound](HosoyaQuinticOrdinaryDensity.lean.in) · [Additional density](HosoyaQuinticAdditionalDensity.lean) · [Earlier three-test law](QuarticExclusionDensity.md)

## Counting the fifth-degree obstruction

In a common normal field, take a primitive fifth root of unity $z$ and set $s=2(z+z^{-1})+1$, so $s^2=5$. Choose $a,b$ satisfying
$$
a^5=(-3+s)/2,\qquad b^5=(27+7s)/22.
$$
The five source roots are $az^i+(az^i)^{-1}$. Multiplying the analogous target traces by 11 gives the roots of the monic integral target. Both parametrizations are injective because neither fifth power equals its inverse. Away from 11 the coordinate change preserves target solubility over the prime field. [Common splitting field](HosoyaQuinticRadicals.lean) · [Root parametrizations](HosoyaQuinticTraceRoots.lean) · [Integral models](HosoyaDicksonRootModels.lean)

The stabilizer of $z$ has index four. Outside it, an automorphism fixes a root on each side. To see this, write its action on the indices as $i\mapsto d\pm mi$, with $z\mapsto z^m$. When $m=-1$ the automorphism fixes $s$ and both fifth powers, forcing the positive choice. In every outside case the slope differs from one, so the affine map has a fixed point. Inside the stabilizer the two actions are translations. [Affine action](HosoyaQuinticAffineAction.lean)

At 61 the source and target have respectively zero and five roots. At 211 they have five and zero. Lean checks these counts in the prime fields and checks separability of both reductions. A simultaneous Frobenius lift at each prime supplies a nonzero translation in one coordinate and zero in the other. The two images generate $\mathbb F_5^2$, so all 25 translation pairs have equal weight in the stabilizer. Exactly four fix a source root and no target root, giving $(1/4)(4/25)=1/25$. [Modular certificates](HosoyaQuinticWitnesses.lean) · [Translation quotient](HosoyaQuinticTranslationLaw.lean) · [Group proportion and prime density](HosoyaQuinticExclusionDensity.lean)

For the strict improvement, 211 passes all three earlier tests and is excluded by the quintic test. Its nine reductions in the combined splitting field are separable. One simultaneous Frobenius witness therefore belongs to the additional event, whose positive group proportion is its relative prime density $\eta$. [Combined proof](HosoyaQuinticAdditionalDensity.lean)

## Scope and prior work

The pinned DeepMind declaration asks whether infinitely many distinct primes equal $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. The lower diagonal is $2F_{n+2}+F_n$. The density here counts primes that cannot divide either sequence at any index. The prime-values question remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original paper](https://arxiv.org/abs/2211.10788) · [Divisor implication](HosoyaPrimaryTowerBounds.lean)

Moree and Stevenhagen treated these Kummer extensions in their work on Lagarias sequence divisors. With their $r=-\varepsilon^2$ and $q=(1-3\varepsilon)/(1-3\bar\varepsilon)$, the displayed fifth powers equal $r^{-1}$ and $r/q$ for $s=\sqrt5$. Their Lemma 4.1 gives field degrees 20 and 100 for $(i,j)=(1,5)$ and $(5,1)$. The difference $1/20-1/100$ agrees with the quintic proportion above. Their full divisor density is conditional on GRH. The finite tests here use the unconditional prime ideal theorem. This contribution formalizes the finite calculation and its strict improvement over the notebook's three-test bound. [Moree–Stevenhagen, §4](https://arxiv.org/pdf/math/9912253#page=7)

## Verification

The pins are Lean 4.33.1, mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb`. The ordinary specialization imports the checked prime ideal theorem from the Tau Ceti port at `bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a`. The pinned and live upstream statement have the same Git blob. DeepMind, Open Math Agents and Left to Solve searches found no matching quintic density proof. [Analytic source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Analytic replay](../../erdos/478/FactorialDeficitDensity.md) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156)

A fresh build and independent kernel replay checked all 77 notebook modules, including the ordinary analytic adapter. All 282 transitive upstream sources matched the DeepMind pin. The 27 printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The 197 external analytic sources matched the pinned closure digest.

For the core, select `HosoyaQuinticAdditionalDensity` in the notebook replay. For the ordinary declarations, use the pinned Tau Ceti environment and snapshot procedure in the quartic note, substituting `HosoyaQuinticOrdinaryDensity` for `HosoyaQuarticNaturalDensity` in both the input filename and the replay target. [Focused replay](../../README.md#replay) · [Ordinary replay commands](QuarticExclusionDensity.md)

Codex assisted with the Lean proofs.
