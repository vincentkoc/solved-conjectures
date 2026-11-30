import Green51PartialMatchingBudget

/-! # Average parity along an odd cycle and across independent blocks -/

open scoped Pointwise

open Finset
open scoped BigOperators
namespace Green51PrivateMatchingMixing

theorem five_switch : ∀ v : Fin 5 → Bool,
    (-3:ℚ)/5 ≤ 𝔼 i : Fin 5, if v i ^^ v (i+1) then (-1:ℚ) else 1 := by
  decide +kernel

theorem product_floor {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (-3:ℚ)/5 ≤ f i ∧ f i ≤ 1) :
    (-3:ℚ)/5 ≤ ∏ i ∈ s,f i ∧ (∏ i ∈ s,f i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => norm_num
  | insert a s ha ih =>
    have x := hf a (mem_insert_self a s)
    have y := ih (fun i hi => hf i (mem_insert_of_mem hi))
    rw [prod_insert ha]
    rcases le_total 0 (∏ i ∈ s,f i) with h|h
    · have l := mul_le_mul_of_nonneg_right x.1 h
      have u := mul_le_mul_of_nonneg_right x.2 h
      constructor <;> linarith [y.2]
    · have l := mul_le_mul_of_nonpos_right x.2 h
      have u := mul_le_mul_of_nonpos_right x.1 h
      constructor <;> linarith [y.1]

theorem flip_budget (p : ℚ) (hp : 0 ≤ p) (cap : p ≤ 4/5) (b : Bool) :
    (if b then 1-p else p) ≤ 1-p/4 := by cases b <;> simp <;> linarith

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.five_switch
#print axioms Green51PrivateMatchingMixing.product_floor
#print axioms Green51PrivateMatchingMixing.flip_budget
