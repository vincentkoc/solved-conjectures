# A complex four-by-four-by-four tensor of rank eight

The multiplication tensor of $\Lambda(\mathbb C^2)$ has CP rank exactly eight. Therefore any maximum rank $R$ of complex $4\times4\times4$ tensors satisfies $8\le R$. The notebook also proves that the maximum exists. The canonical file records the generic rank seven and the classical upper bound ten. Together these leave eight, nine and ten as possibilities for the maximum. [Recorded dimension-four bounds](https://github.com/google-deepmind/formal-conjectures/pull/7047) · [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) · [Survey, equation (4.25)](https://arxiv.org/pdf/1912.06854v4#page=28) · [Rank-eight witness and bound](CubicTensorRankEight.lean)

Use the ordered basis $1,x,y,xy$, with $x^2=y^2=0$ and $yx=-xy$. If the inputs are $(a_0,a_1,a_2,a_3)$ and $(b_0,b_1,b_2,b_3)$, the four outputs are
$$a_0b_0,\quad a_0b_1+a_1b_0,\quad a_0b_2+a_2b_0,\quad
a_0b_3+a_3b_0+a_1b_2-a_2b_1.$$
Three rank-one terms supply $a_0b_0$, $a_0b_3$ and $a_3b_0$ in their respective outputs. Reversing the sign of the scalar component of the second input and permuting and signing the three remaining outputs gives the $3\times3$ determinant tensor. The other five terms come from Krishna and Makam’s integral determinant formula. Lean checks all 64 structure constants and constructs eight products in the original complex holor format. [Krishna–Makam, §2](https://emis.de/ft/34317#page=3) · [Integer algorithm and holor products](CubicExteriorEightProducts.lean)

For the lower bound, start from any presentation with seven terms. Eliminate the $xy$ coordinate of each input and the scalar output. At each step the pivot slice is nonzero, so one term can be removed at the price of arbitrary multiples of that slice in the others. The three substitutions would give a four-term presentation of a $3\times3\times3$ tensor with seven variable coefficients. Its $9\times9$ Koszul flattening is injective for every choice of the coefficients: the nine linear equations for the kernel force all coordinates to vanish. A pure term contributes matrix rank at most two, since its flattening factors through a skew-symmetric cross-product matrix. Four terms thus give rank at most eight, a contradiction. [Substitution method, Proposition 3.1](https://arxiv.org/pdf/1504.03732#page=8) · [Three pivots](CubicExteriorMultiplication.lean) · [Residual kernel](CubicTensorKoszulCore.lean) · [Flattening rank](CubicTensorKoszulRank.lean)

Bläser classified associative algebras attaining the Alder–Strassen lower bound for bilinear complexity. This notebook provides a direct certificate for the displayed multiplication tensor in the pinned CP-rank definition. It uses the standard slice-substitution argument and a small flattening. The unrestricted cubic maximum and the exact dimension-four maximum remain open. [Bläser’s classification](https://doi.org/10.1137/S0097539703438277) · [Original coordinate comparison](CubicTensorHolorCoordinates.lean)

## Lean verification

The original conjecture source and eight notebook modules passed fresh exact-name kernel replay on Lean 4.33.1. The 11 development and independent object parts matched byte for byte. All 21 embedded reports, a separate inventory of 50 named declarations, and the three literal-comparison reports below used only standard Lean axioms. The witness, its exact rank, the existence of a maximum, and the lower bound use none of the open declarations.

Replay `CubicTensorRankEight` using the notebook's focused runner in the pinned Lake environment. On the resulting objects the following file compares the format, rank and maximality predicate directly with upstream.

```lean
import CubicTensorRankEight

/-! The original dimension-four format, holor rank and maximal-rank predicate. -/

set_option pp.fullNames true

open Arxiv.«0805.3777» Arxiv.«0805.3777».ExteriorRank

example : (type_of% @Arxiv.«0805.3777».isMaxRank_cube) =
    (∀ {n : ℕ}, 1 ≤ n → IsMaxRank [n,n,n] (isMaxRank_cube.answer n)) := rfl

example (R : ℕ) : IsMaxRank [4,4,4] R ↔
    IsGreatest (Set.range (fun T : Holor ℂ [4,4,4] => T.cprank)) R := Iff.rfl

example : exteriorHolor.cprank = 8 := exterior_rank_eight

example {R : ℕ} (hR : IsMaxRank [4,4,4] R) : 8 ≤ R := cube_four_lower hR

example : ∃ R : ℕ, IsMaxRank [4,4,4] R ∧ 8 ≤ R := maximum_exists

#print axioms Arxiv.«0805.3777».ExteriorRank.exterior_rank_eight
#print axioms Arxiv.«0805.3777».ExteriorRank.cube_four_lower
#print axioms Arxiv.«0805.3777».ExteriorRank.maximum_exists
```
