import Mathlib

/-! Finite independent sampling, including the generating function for disjoint groups of sites. -/
namespace Green35SidonRounding
open Finset

variable {α β : Type*} [DecidableEq α]

noncomputable def weight (U : Finset α) (p : α → ℝ) (S : Finset α) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ U \ S, (1-p i)

noncomputable def expect (U : Finset α) (p : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, weight U p S * f S

def marked (T S : Finset α) : ℝ := if T⊆S then 1 else 0

theorem expect_marked (U : Finset α) (p : α → ℝ) {T : Finset α} (sub : T⊆U) :
    expect U p (marked T) = ∏ i ∈ T, p i := by
  classical
  let q (i : α) : ℝ := if i∈T then 0 else 1-p i
  have fac := prod_add p q U
  have left : (∏ i ∈ U, (p i+q i)) = ∏ i ∈ T, p i := by
    calc _ = ∏ i ∈ U, (if i∈T then p i else 1) := by
           apply prod_congr rfl;intro i _;by_cases h : i∈T <;> simp [q,h]
         _ = _ := by rw [prod_ite_mem,inter_eq_right.mpr sub]
  rw [←left,fac,expect]
  apply sum_congr rfl;intro S hS
  by_cases h : T⊆S
  · simp only [marked,if_pos h,mul_one,weight]
    congr 1
    apply prod_congr rfl;intro i hi
    exact (if_neg (fun z => (mem_sdiff.mp hi).2 (h z))).symm
  · obtain ⟨i,it,miss⟩ := not_subset.mp h
    have zero : ∏ j ∈ U \ S, q j = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨sub it,miss⟩) (if_pos it)
    simp [marked,h,zero]

theorem expect_one (U : Finset α) (p : α → ℝ) : expect U p (fun _ => 1) = 1 := by
  simpa [show marked (∅ : Finset α) = (fun _ => 1) by funext S;simp [marked]] using
    expect_marked U p (T:=∅) (empty_subset _)

theorem weight_nonneg {U S : Finset α} {p : α → ℝ} (sub : S⊆U)
    (hp : ∀ i∈U, p i ∈ Set.Icc 0 1) : 0 ≤ weight U p S := by
  exact mul_nonneg (prod_nonneg (fun i hi => (hp i (sub hi)).1))
    (prod_nonneg (fun i hi => sub_nonneg.mpr (hp i (mem_sdiff.mp hi).1).2))

theorem expect_sum (U : Finset α) (p : α → ℝ) (D : Finset β) (f : β → Finset α → ℝ) :
    expect U p (fun S => ∑ e ∈ D, f e S) = ∑ e ∈ D, expect U p (f e) := by
  simp only [expect,mul_sum]
  rw [sum_comm]

theorem expect_const_mul (U : Finset α) (p : α → ℝ) (r : ℝ) (f : Finset α → ℝ) :
    expect U p (fun S => r*f S) = r*expect U p f := by
  simp only [expect,mul_sum]
  apply sum_congr rfl;intro S _;ring

private theorem marked_prod (D : Finset β) (t : β → Finset α) (S : Finset α) :
    (∏ e ∈ D, marked (t e) S) = marked (D.biUnion t) S := by
  simp only [marked,prod_boole]
  congr 1
  exact propext (by simp [Finset.biUnion_subset_iff_forall_subset])

/-- Product formula for the joint generating function of disjoint site sets. -/
theorem matching_product (U : Finset α) (p : α → ℝ) (E : Finset β) (t : β → Finset α)
    (sub : ∀ e∈E, t e ⊆ U) (disj : (E : Set β).PairwiseDisjoint t) (u : β → ℝ) :
    expect U p (fun S => ∏ e ∈ E, (1+u e*marked (t e) S)) =
      ∏ e ∈ E, (1+u e*(∏ i ∈ t e, p i)) := by
  classical
  simp_rw [prod_one_add]
  rw [expect_sum]
  apply sum_congr rfl;intro D hD
  have de := mem_powerset.mp hD
  have du : D.biUnion t ⊆ U := by
    intro i hi;obtain ⟨e,ed,it⟩ := mem_biUnion.mp hi;exact sub e (de ed) it
  have dd : (D : Set β).PairwiseDisjoint t :=
    fun _ hi _ hj ne => disj (de hi) (de hj) ne
  simp_rw [prod_mul_distrib,marked_prod]
  rw [expect_const_mul,expect_marked _ _ du,prod_biUnion dd]

#print axioms weight
#print axioms expect
#print axioms marked
#print axioms expect_marked
#print axioms expect_one
#print axioms weight_nonneg
#print axioms expect_sum
#print axioms expect_const_mul
#print axioms matching_product
end Green35SidonRounding
