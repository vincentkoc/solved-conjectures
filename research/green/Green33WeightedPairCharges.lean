import Mathlib

/-! The cost in the two input sets controls how many compatible mixed pairs
can repair residual quotient sums. -/
open Finset
namespace Green33WeightedFrontier
variable {α β : Type*}

def expansion (A : Finset α) (b : α → ℕ) : ℝ :=
  ∑ a∈A, ((b a:ℝ)-1)

noncomputable def charge (U : Finset β) (d : β → ℕ) : ℝ :=
  ∑ u∈U, 1/(d u:ℝ)

def widePairs (A : Finset α) (U : Finset β) (b : α → ℕ) (d : β → ℕ) :=
  (A ×ˢ U).filter (fun p => d p.2≤b p.1)

private theorem charge_by {A : Finset α} {U : Finset β} {b : α → ℕ} {d : β → ℕ}
    (w : α → ℝ) (z : β → ℝ) (wp : ∀ a∈A, 0≤w a) (zp : ∀ u∈U, 0≤z u)
    (valid : ∀ a∈A, ∀ u∈U, d u≤b a → 1≤w a*z u) :
    ((widePairs A U b d).card:ℝ) ≤ (∑ a∈A,w a)*(∑ u∈U,z u) := by
  classical
  let E := widePairs A U b d
  have left : (E.card:ℝ)≤∑ p∈E,w p.1*z p.2 := by
    rw [show (E.card:ℝ)=∑ _∈E,(1:ℝ) by simp]
    apply sum_le_sum
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    exact valid _ (mem_product.mp mem).1 _ (mem_product.mp mem).2 h
  have ext : (∑ p∈E,w p.1*z p.2)≤∑ p∈A ×ˢ U,w p.1*z p.2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p hp _ =>
      mul_nonneg (wp _ (mem_product.mp hp).1) (zp _ (mem_product.mp hp).2))
  refine left.trans (ext.trans_eq ?_)
  rw [sum_product]
  simp only [←mul_sum,←sum_mul]

theorem mixed_pair_charges (A : Finset α) (U : Finset β) (b : α → ℕ) (d : β → ℕ)
    (base : ∀ a∈A,1≤b a) (high : ∀ u∈U,2≤d u) :
    ((widePairs A U b d).card:ℝ) ≤ 2*expansion A b*charge U d ∧
    ((widePairs A U b d).card:ℝ) ≤ (∑ a∈A,(b a:ℝ))*charge U d := by
  have zp (u) (_ : u∈U) : 0≤1/(d u:ℝ) := by positivity
  constructor
  · have wp (a) (ha : a∈A) : 0≤2*((b a:ℝ)-1) := by
      have h : (1:ℝ)≤b a := by exact_mod_cast base a ha
      linarith
    have valid (a) (_ : a∈A) (u) (hu : u∈U) (h : d u≤b a) :
        1≤(2*((b a:ℝ)-1))*(1/(d u:ℝ)) := by
      have dh : (2:ℝ)≤d u := by exact_mod_cast high u hu
      have bh : (d u:ℝ)≤b a := by exact_mod_cast h
      rw [mul_one_div]
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    simpa only [expansion,charge,mul_sum] using charge_by _ _ wp zp valid
  · have valid (a) (_ : a∈A) (u) (hu : u∈U) (h : d u≤b a) :
        1≤(b a:ℝ)*(1/(d u:ℝ)) := by
      have dh : (2:ℝ)≤d u := by exact_mod_cast high u hu
      rw [mul_one_div]
      apply (le_div_iff₀ (by linarith)).mpr
      simpa using (show (d u:ℝ)≤b a by exact_mod_cast h)
    exact charge_by _ _ (fun _ _ => Nat.cast_nonneg _) zp valid

#print axioms mixed_pair_charges
end Green33WeightedFrontier
