import Mathlib

/-! A finite union estimate turns a variance bound for each orbit site
into one bound for prime seeds failing at any selected site. -/
namespace CunninghamChain.PrivateFactors
open Finset
noncomputable section

theorem deficit_union_bound {α β : Type*} [DecidableEq α] (P : Finset α) (I : Finset β)
    (value : α→β→ℝ) (μ t V : ℝ) (ht : 0<t)
    (moment : ∀ i∈I, ∑ p∈P,(value p i-μ)^2 ≤ V) :
    (((P.filter fun p => ∃ i∈I, value p i < μ-t).card : ℝ)*t^2) ≤ I.card*V := by
  classical
  let bad (i : β) := P.filter fun p => value p i < μ-t
  have single (i : β) (hi : i∈I) : ((bad i).card:ℝ)*t^2 ≤ V := by
    calc
      _ = ∑ _p∈bad i,t^2 := by simp
      _ ≤ ∑ p∈bad i,(value p i-μ)^2 := by
        apply sum_le_sum
        intro p hp
        have h := (mem_filter.mp hp).2
        nlinarith [sq_nonneg (μ-value p i-t),mul_pos ht (show 0<μ-value p i-t by linarith)]
      _ ≤ ∑ p∈P,(value p i-μ)^2 := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
      _ ≤ V := moment i hi
  have cov : (P.filter fun p => ∃ i∈I,value p i < μ-t) ⊆ I.biUnion bad := by
    intro p hp
    obtain ⟨mem,i,hi,h⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem,h⟩⟩
  have card : (((P.filter fun p => ∃ i∈I,value p i < μ-t).card):ℝ) ≤
      ∑ i∈I,((bad i).card:ℝ) := by exact_mod_cast (card_le_card cov).trans (card_biUnion_le ..)
  calc
    _ ≤ (∑ i∈I,((bad i).card:ℝ))*t^2 := mul_le_mul_of_nonneg_right card (sq_nonneg _)
    _ = ∑ i∈I,((bad i).card:ℝ)*t^2 := sum_mul ..
    _ ≤ ∑ _i∈I,V := sum_le_sum fun i hi => single i hi
    _ = _ := by simp

#print axioms deficit_union_bound
end
end CunninghamChain.PrivateFactors
