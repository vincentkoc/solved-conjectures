import Green53TypicalStarBlockers
import Green53TypicalExactCapTests

/-! # Explicit exceptional fractions for the combined tests -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical

noncomputable def loss_rate (K d : ℕ) : ℝ := 2^d*((2^d-1)/2^d)^K

noncomputable def fail_share (K n : ℕ) (P : (Fin K → Frame n) → Prop) : ℝ :=
  ((univ.filter fun b => ¬P b).card:ℝ)/Fintype.card (Fin K→Frame n)

theorem rate_nonneg (K d : ℕ) : 0≤loss_rate K d := by
  have h : 1≤(2:ℝ)^d := one_le_pow₀ (by norm_num)
  unfold loss_rate
  positivity

theorem combined_rate (K d : ℕ) : ∀ᶠ n in atTop,
    fail_share K n (fun b => exact_caps b ∧ all_columns b d) ≤
      (1/2:ℝ)^(n/8)+(4*2^d)^K*(loss_rate K d)^n := by
  classical
  filter_upwards [typical_caps K] with n hn
  let N := Fintype.card (Fin K→Frame n)
  have posN : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos
  let A := univ.filter fun b : Fin K→Frame n => ¬exact_caps b
  let B := univ.filter fun b : Fin K→Frame n => ¬all_columns b d
  have sub : (univ.filter fun b : Fin K→Frame n => ¬(exact_caps b ∧ all_columns b d)) ⊆ A∪B := by
    intro x hx
    by_cases h : exact_caps x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hx).2 ⟨h,e⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ca : (A.card:ℝ)*(2:ℝ)^(n/8)≤N := by exact_mod_cast hn
  have cb : (B.card:ℝ)≤(N:ℝ)*(4*2^d)^K*(loss_rate K d)^n := tuple_rate K n d
  have size := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le A B))
  rw [Nat.cast_add] at size
  have first := (le_div_iff₀ (by positivity)).mpr ca
  let Bad := univ.filter fun b : Fin K→Frame n => ¬(exact_caps b ∧ all_columns b d)
  have frac : fail_share K n (fun b => exact_caps b ∧ all_columns b d)=(Bad.card:ℝ)/N := by
    unfold fail_share
    congr 2
    apply congrArg Finset.card
    ext x
    simp [Bad]
  rw [frac,div_le_iff₀ posN]
  have total : (Bad.card:ℝ) ≤ (N:ℝ)/2^(n/8)+(N:ℝ)*(4*2^d)^K*(loss_rate K d)^n :=
    size.trans (add_le_add first cb)
  apply total.trans_eq
  rw [div_pow,one_pow]
  ring

theorem combined_limit (K d : ℕ) (subcritical : loss_rate K d<1) :
    Tendsto (fun n => fail_share K n (fun b => exact_caps b ∧ all_columns b d)) atTop (𝓝 0) := by
  have divgrow : Tendsto (fun n : ℕ => n/8) atTop atTop :=
    tendsto_atTop.mpr fun m => eventually_atTop.mpr ⟨8*m,fun _ _ => by omega⟩
  have half := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp divgrow
  have rest := (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg K d) subcritical).const_mul ((4*2^d : ℝ)^K)
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold fail_share; positivity)) (combined_rate K d)
  simpa only [Function.comp_apply,mul_zero,add_zero] using half.add rest

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.loss_rate
#print axioms Green53MedianAffineBlocking.fail_share
#print axioms Green53MedianAffineBlocking.rate_nonneg
#print axioms Green53MedianAffineBlocking.combined_rate
#print axioms Green53MedianAffineBlocking.combined_limit
