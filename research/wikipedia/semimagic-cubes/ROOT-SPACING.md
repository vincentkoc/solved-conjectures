# Root spacing in a semimagic square of cubes

Let nine distinct positive cubes form a \(3\times3\) grid with equal row and column sums. Write \(R\) and \(R+H\) for its actual smallest and largest cube roots. Then \(H^2>24R\). More generally, if every root lies in \(a+d\{0,\ldots,K\}\), where \(a,d>0\) and \(\gcd(a,d)=1\), let \(C=2\) when \(3\mid d\) and \(C=6\) otherwise. Both \(K\ge Cd\) and \(K^2>4Ca\) hold. The existence of such a grid remains open. [Pinned natural-matrix question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MagicSquares.lean) · [Theorems on the original matrix](SemimagicCubeOriginal.lean)

## Three equalities of pairs

Subtract column \(i\) from row \(i\) for each of the three diagonal cells. Cancelling the common cube leaves two disjoint pairs with equal sums of cubes. Write \(\delta_i\) for the signed difference of the two *root* sums. Each \(\delta_i\) is nonzero. Two positive pairs agreeing on both their root sum and their cube sum agree on their product, hence on the unordered pair, contradicting distinctness. The three signed differences sum to zero since each off-diagonal entry appears once with each sign. If \(D>0\) divides all three, some \(|\delta_i|\ge2D\). [Pair rigidity](SemimagicCubeChord.lean) · [Three signed differences](SemimagicCubeDiagonal.lean)

The difference between the cubic and its chord over \([R,R+H]\) yields \(2R|\delta_i|<H^2\). Ordinary cubes satisfy \(x^3\equiv x\bmod 6\), so \(D=6\) gives the claimed bound. For roots \(a+dz\), expansion of the cube identity and coprimality give the stronger divisor \(D=Cd^2\) for each root-sum difference. Now \(|\delta_i|\le2dK\) and \(H=dK\) is an admissible interval width. The two estimates give the separate constraints on \(K\). [Cubic chord](SemimagicCubeChord.lean) · [Progression congruence](SemimagicCubeProgression.lean) · [Grid bounds](SemimagicCubeProgressionGrid.lean)

Garaev, Garayev and Konyagin give a sharp short-interval Sidon bound for one equality of two sums of two cubes. Their Theorem 2 includes the coefficient \(38/3\) in the squared-root-width scale. The grid proof uses the zero sum of three nonzero differences and the congruences for roots in a primitive progression. [Garaev–Garayev–Konyagin, Theorem 2](https://arxiv.org/pdf/2602.08807v2)

## Kernel replay

The independent build checked the pinned host and six new source modules and reproduced nine object parts. The ten embedded reports, all 22 named declarations across the six modules (eight private), and the five named reports in the original comparison used only standard axioms.

```lean
import SemimagicCubeOriginal

/-! Compare both spacing bounds with the positive natural cubes and equal line sums of the pinned question. -/

set_option pp.fullNames true

open Finset MagicSquares

#check (@MagicSquares.exists_semi_magic_square_cubes :
  ∃ m : Fin 3 → Fin 3 → ℕ, ∃ t : ℕ, m.Injective2 ∧
    (∀ i j, ∃ n : ℕ, 0<n ∧ m i j=n^3) ∧ (∀ i, ∑ j, m i j=t) ∧ (∀ j, ∑ i, m i j=t))

example (m : Fin 3 → Fin 3 → ℕ) (t : ℕ) (inj : m.Injective2)
    (cubes : ∀ i j, ∃ n : ℕ, 0<n ∧ m i j=n^3)
    (rows : ∀ i, ∑ j, m i j=t) (cols : ∀ j, ∑ i, m i j=t) :
    ∃ R H : ℕ, (∃ i j, m i j=R^3) ∧ (∃ i j, m i j=(R+H)^3) ∧
      (∀ i j, R^3 ≤ m i j ∧ m i j ≤ (R+H)^3) ∧ 24*R < H^2 :=
  CubeSpacing.original_diameter m t inj cubes rows cols

example (m : Fin 3 → Fin 3 → ℕ) (t a d K : ℕ) (inj : m.Injective2)
    (rows : ∀ i, ∑ j, m i j=t) (cols : ∀ j, ∑ i, m i j=t)
    (ha : 0<a) (hd : 0<d) (cop : a.Coprime d)
    (roots : ∀ i j, ∃ z : ℕ, z≤K ∧ m i j=(a+d*z)^3) :
    let C : ℕ := if 3 ∣ d then 2 else 6
    C*d ≤ K ∧ 4*C*a < K^2 :=
  CubeSpacing.original_progression m t inj rows cols a d K ha hd cop roots

#print axioms MagicSquares.CubeSpacing.pair_gap
#print axioms MagicSquares.CubeSpacing.diagonal_gap
#print axioms MagicSquares.CubeSpacing.root_pair_divisibility
#print axioms MagicSquares.CubeSpacing.original_diameter
#print axioms MagicSquares.CubeSpacing.original_progression
```
