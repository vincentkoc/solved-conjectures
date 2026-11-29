import Green51PartialMatchingSigns
import Mathlib.Algebra.BigOperators.Expect

/-! # Products of the local parity biases -/

open Finset Green51SixBlocks
open scoped BigOperators
namespace Green51PartialMatchings

def bias (H : Finset Edge) : ℚ := 𝔼 x : Choice, (paritySign H x : ℚ)

theorem bias_empty : bias ∅ = 1 := by simp [bias, paritySign, Fintype.expect_const]

theorem bias_bounds (H : Finset Edge) (hit : H.Nonempty) :
    -5/7 ≤ bias H ∧ bias H ≤ 23/35 := by
  have n : Fintype.card Choice = 105 := by decide
  obtain ⟨l,u⟩ := sign_range H hit
  rw [bias, Fintype.expect_eq_sum_div_card, n, ← Int.cast_sum]
  have left : (-75:ℚ) ≤ ((∑ x, paritySign H x : ℤ) : ℚ) := by exact_mod_cast l
  have right : ((∑ x, paritySign H x : ℤ) : ℚ) ≤ 69 := by exact_mod_cast u
  constructor <;> linarith

private theorem two_factors {x y : ℚ} (hx : -5/7 ≤ x ∧ x ≤ 23/35)
    (hy : -5/7 ≤ y ∧ y ≤ 23/35) : -23/49 ≤ x*y ∧ x*y ≤ 23/35 := by
  rcases le_total 0 y with h|h
  · have l := mul_le_mul_of_nonneg_right hx.1 h
    have u := mul_le_mul_of_nonneg_right hx.2 h
    constructor <;> linarith [hy.2]
  · have l := mul_le_mul_of_nonpos_right hx.2 h
    have u := mul_le_mul_of_nonpos_right hx.1 h
    constructor <;> linarith [hy.1]

private theorem nonempty_product {ι : Type*} [DecidableEq ι] (H : ι → Finset Edge) (s : Finset ι)
    (active : ∀ i ∈ s, (H i).Nonempty) (ne : s.Nonempty) :
    -5/7 ≤ ∏ i ∈ s, bias (H i) ∧ (∏ i ∈ s, bias (H i)) ≤ 23/35 := by
  induction s using Finset.induction with
  | empty => simp at ne
  | insert i s hi ih =>
    have xi := bias_bounds _ (active i (mem_insert_self i s))
    rw [prod_insert hi]
    by_cases h : s.Nonempty
    · have pair := two_factors xi (ih (fun j hj => active j (mem_insert_of_mem hj)) h)
      exact ⟨by linarith [pair.1],pair.2⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using xi

theorem product_lower {ι : Type*} [Fintype ι] (H : ι → Finset Edge) :
    -5/7 ≤ ∏ i, bias (H i) := by
  classical
  let A := univ.filter fun i => (H i).Nonempty
  have restrict : (∏ i ∈ A, bias (H i)) = ∏ i, bias (H i) := by
    apply prod_subset (filter_subset _ _)
    intro i _ hi
    have : H i = ∅ := Finset.not_nonempty_iff_eq_empty.mp fun h =>
      hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [this, bias_empty]
  rw [← restrict]
  by_cases h : A.Nonempty
  · exact (nonempty_product H A (fun i hi => (mem_filter.mp hi).2) h).1
  · norm_num [Finset.not_nonempty_iff_eq_empty.mp h]

theorem shared_product_lower {ι : Type*} [Fintype ι] (H : ι → Finset Edge)
    {i j : ι} (ne : i ≠ j) (hi : (H i).Nonempty) (hj : (H j).Nonempty) :
    -23/49 ≤ ∏ b, bias (H b) := by
  classical
  let A := univ.filter fun b => (H b).Nonempty
  have mem (b : ι) (h : (H b).Nonempty) : b ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
  have restrict : (∏ b ∈ A, bias (H b)) = ∏ b, bias (H b) := by
    apply prod_subset (filter_subset _ _)
    intro b _ hb
    rw [Finset.not_nonempty_iff_eq_empty.mp (fun h => hb (mem b h)), bias_empty]
  rw [← restrict, ← mul_prod_erase _ _ (mem i hi)]
  exact (two_factors (bias_bounds _ hi) (nonempty_product H _ (fun b hb =>
    (mem_filter.mp (mem_erase.mp hb).2).2) ⟨j, mem_erase.mpr ⟨ne.symm, mem j hj⟩⟩)).1

/-- Under independent uniform choices, the average of the product factors. -/
theorem product_average {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (f : ι → Ω → ℚ) :
    (𝔼 x : ι → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 s, f i s := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← Fintype.prod_sum, prod_div_distrib]
  simp [Fintype.card_fun]

theorem coordinate_average {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω] (i : ι) (f : Ω → ℚ) :
    (𝔼 x : ι → Ω, f (x i)) = 𝔼 s, f s := by
  classical
  let g (j : ι) (s : Ω) : ℚ := if j=i then f s else 1
  have row (x : ι → Ω) : (∏ j, g j (x j)) = f (x i) := by simp [g]
  have col (j : ι) : (𝔼 s, g j s) = if j=i then (𝔼 s, f s) else 1 := by
    by_cases h : j=i <;> simp [g,h,Fintype.expect_const]
  simpa only [row, col, prod_ite_eq', mem_univ, if_true] using product_average g

end Green51PartialMatchings
#print axioms Green51PartialMatchings.bias
#print axioms Green51PartialMatchings.bias_empty
#print axioms Green51PartialMatchings.bias_bounds
#print axioms Green51PartialMatchings.product_lower
#print axioms Green51PartialMatchings.shared_product_lower
#print axioms Green51PartialMatchings.product_average
#print axioms Green51PartialMatchings.coordinate_average
