import Green51SharpFourPrivateLoss
import Green51MixedPrivateBalance

/-! # Sharp four-site loss in the near-extremal matching bound -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators
namespace Green51ExactFourMatchingLoss

theorem private_stability {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z) (grow : Expands Q)
    (t : ℚ) (lo : 0≤ t) (hi : t≤1/2) :
    30*(Fintype.card ι:ℚ)+(21/4-(35/12)*t)*(∑ b,privateCost Z Q b)+
      t*(∑ b,exceptional (exclusive Z Q b).card) ≤ 9*(Z.card:ℚ) := by
  have w : (0:ℚ)≤(35/12)*(1+t) := by linarith
  have h := mixed_balance_of_four Z Q sub grow ((35/12)*(1+t)) t w lo hi
    (fun P A size subA expand => by
      have mass := mul_le_mul_of_nonneg_left (four_private_optimum P size A subA expand) w
      linarith)
  convert h using 1 <;> ring

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.private_stability
