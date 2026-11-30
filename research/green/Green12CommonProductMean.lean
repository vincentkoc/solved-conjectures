import Mathlib

/-! # A finite product lower bound from reciprocal marginals -/

namespace Green12CommonProductMean

open Finset Real

/-- The logarithmic mean inequality with an unnormalized finite sum. -/
theorem sum_log_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (pos : ∀ x, 0 < f x) :
    ∑ x, log (f x) ≤ Fintype.card α * log ((∑ x, f x)/(Fintype.card α)) := by
  let m : ℝ := Fintype.card α
  let c : ℝ := (∑ x, f x)/m
  have mp : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have sp : 0 < ∑ x, f x := sum_pos (fun x _ => pos x) univ_nonempty
  have cp : 0 < c := div_pos sp mp
  have bound (x : α) : log (f x)-log c ≤ f x / c - 1 := by
    rw [← log_div (pos x).ne' cp.ne']
    exact log_le_sub_one_of_pos (div_pos (pos x) cp)
  have total := sum_le_sum (s:=univ) fun x _ => bound x
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←sum_div] at total
  have eq : (∑ x, f x)/c=m := by dsimp [c]; field_simp
  rw [eq] at total
  change _ ≤ m*log c
  dsimp only [m] at total
  linarith

/-- Finite Hölder in the special case where each column has product one.
It gives a lower bound on a product average using reciprocal averages only. -/
theorem product_of_sums {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : ι → α → ℝ) (pos : ∀ i x, 0 < f i x) (one : ∀ x, ∏ i, f i x=1) :
    (Fintype.card α:ℝ)^Fintype.card ι ≤ ∏ i, ∑ x, f i x := by
  let m : ℝ := Fintype.card α
  let C (i : ι) := (∑ x, f i x)/m
  have mp : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have sp (i : ι) : 0 < ∑ x, f i x := sum_pos (fun x _ => pos i x) univ_nonempty
  have cp (i : ι) : 0 < C i := div_pos (sp i) mp
  have bound (i : ι) : ∑ x, log (f i x) ≤ m*log (C i) := sum_log_le _ (pos i)
  have total := sum_le_sum (s:=univ) fun i _ => bound i
  rw [sum_comm,← mul_sum] at total
  have zero (x : α) : ∑ i, log (f i x) = 0 := by
    rw [← log_prod (fun i _ => (pos i x).ne'),one,log_one]
  simp only [zero,sum_const_zero] at total
  have pp : 0 < ∏ i, C i := prod_pos (fun i _ => cp i)
  have nonneg : 0 ≤ log (∏ i, C i) := by
    rw [log_prod (fun i _ => (cp i).ne')]
    exact nonneg_of_mul_nonneg_right total mp
  have le : 1 ≤ ∏ i, C i := (log_nonneg_iff pp).mp nonneg
  change 1 ≤ ∏ i, ((∑ x, f i x)/m) at le
  rw [prod_div_distrib,prod_const,card_univ] at le
  simpa [m] using (le_div_iff₀ (pow_pos mp _)).mp le

end Green12CommonProductMean

#print axioms Green12CommonProductMean.sum_log_le
#print axioms Green12CommonProductMean.product_of_sums
