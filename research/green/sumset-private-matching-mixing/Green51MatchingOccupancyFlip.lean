import Green51IndependentMatchingSigns

/-! # Every fixed matching can only preserve or reverse a shared parity bit -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching
open scoped BigOperators
namespace Green51PrivateMatchingMixing

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem abs_sign (A : Finset β) (z : β) : |sign A z|=1 := by
  unfold sign
  split <;> norm_num

theorem focused_cap (Q L : ι → Edge → Finset β) (v : ι → Plan) (ok : ∀ b,Admissible (L b) (v b)) (z : β) :
    0 ≤ hitProb Q (focus ∘ v) z ∧ hitProb Q (focus ∘ v) z ≤ 4/5 := by
  constructor
  · apply expect_nonneg
    intro x _
    split <;> norm_num
  · have perhi (b : ι) : (𝔼 i : Fin 5,sign (bits (Q b) (select (focus (v b)) i)) z) ≤ 1 := by
      calc
        _ ≤ 𝔼 _i : Fin 5,(1:ℚ) := by
          apply expect_le_expect
          intro i _
          unfold sign
          split <;> norm_num
        _ = 1 := Fintype.expect_const _
    have lo := (product_floor univ _ (fun b _ => ⟨focus_sign_floor (Q b) (L b) z (ok b),perhi b⟩)).1
    have avg := selection_average Q (focus ∘ v) z
    simp only [Function.comp_apply] at avg
    linarith

theorem occupancy_flip (Q L : ι → Edge → Finset β) (v : ι → Plan) (ok : ∀ b,Admissible (L b) (v b)) (z : β) :
    hitProb Q v z ≤ 1-hitProb Q (focus ∘ v) z/4 := by
  have localAbs (V : Plan) (A : Edge → Finset β) :
      |𝔼 i : Fin 5, sign (bits A (select V i)) z| = |𝔼 i : Fin 5,sign (bits A (select (focus V) i)) z| := by
    cases V with
    | fixed M => simp [select,focus,Fintype.expect_const,abs_sign]
    | cycle w => rfl
  have absEq : |1-2*hitProb Q v z| = |1-2*hitProb Q (focus ∘ v) z| := by
    rw [selection_average,selection_average,Finset.abs_prod,Finset.abs_prod]
    exact prod_congr rfl (fun b _ => localAbs (v b) (Q b))
  obtain ⟨h0,h4⟩ := focused_cap Q L v ok z
  rcases abs_eq_abs.mp absEq with same|opp <;> linarith

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.abs_sign
#print axioms Green51PrivateMatchingMixing.focused_cap
#print axioms Green51PrivateMatchingMixing.occupancy_flip
