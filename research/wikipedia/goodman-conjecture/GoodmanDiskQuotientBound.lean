import GoodmanRationalComparison

/-! Goodman's original bound for regular rational functions of degree at most the valency. -/
open Filter Finset
open scoped Topology
namespace GoodmanConjecture.RationalCoefficients

/-- The germ has a quotient representation of degree at most `p` which is regular on the disk. -/
def DiskQuotient (f : ℂ → ℂ) (p : ℕ) : Prop :=
  ∃ P Q : Polynomial ℂ, P.natDegree ≤ p ∧ Q.natDegree ≤ p ∧
    (∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) ∧ f =ᶠ[𝓝 0] (fun z => P.eval z/Q.eval z)

private theorem range_shift (f : ℕ → ℝ) (p : ℕ) :
    ∑ i ∈ range p, f (i+1) = ∑ k ∈ Icc 1 p, f k := by
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem weight_nonneg {p n k : ℕ} (hk : k ≤ p) (hn : p < n) :
    0 ≤ goodmanWeight p n k := by
  have lt : (k : ℝ) < n := by exact_mod_cast hk.trans_lt hn
  have npos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) lt
  have plus : (0 : ℝ) < n+k := by positivity
  have sq : 0 < (n : ℝ)^2-k^2 := by nlinarith [mul_pos (sub_pos.mpr lt) plus]
  unfold goodmanWeight
  positivity

theorem rational_weights {f : ℂ → ℂ} {p n : ℕ} (hp : 0 < p) (hn : p < n)
    (rat : DiskQuotient f p) :
    ‖coeff f n‖ ≤ ∑ i ∈ range p, weight p (n-1) i*‖coeff f (i+1)‖ := by
  obtain ⟨P,Q,hP,hQ,reg,eq⟩ := rat
  have hc (k : ℕ) : coeff f k=coeff (fun z => P.eval z/Q.eval z) k := by
    unfold coeff
    rw [Filter.EventuallyEq.iteratedDeriv_eq k eq]
  simp only [hc]
  exact quotient_envelope hp hn hP hQ reg

theorem rational_moment {f : ℂ → ℂ} {p n : ℕ} (hp : 0 < p) (hn : p < n)
    (rat : DiskQuotient f p) :
    (n : ℝ)*‖coeff f n‖ ≤ ∑ k ∈ Icc 1 p, (k : ℝ)*goodmanWeight p n k*‖coeff f k‖ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have b := mul_le_mul_of_nonneg_left (rational_weights hp hn rat)
    (show (0 : ℝ) ≤ (m+1 : ℕ) by positivity)
  rw [Finset.mul_sum] at b
  apply b.trans
  rw [← range_shift (fun k => (k : ℝ)*goodmanWeight p (m+1) k*‖coeff f k‖)]
  apply sum_le_sum
  intro i hi
  simp only [Nat.cast_add,Nat.cast_one]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coefficient_comparison (mem_range.mp hi) (by omega)) (norm_nonneg _)

theorem improved_goodman {f : ℂ → ℂ} {p n : ℕ} (hp : 0 < p) (hn : p < n)
    (rat : DiskQuotient f p) : (n : ℝ)*‖coeff f n‖ ≤ p*goodmanBound f p n := by
  apply (rational_moment hp hn rat).trans
  unfold goodmanBound
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have le : (i : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hi).2
  change (i : ℝ)*goodmanWeight p n i*‖coeff f i‖ ≤ p*(goodmanWeight p n i*‖coeff f i‖)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right le (mul_nonneg (weight_nonneg (mem_Icc.mp hi).2 hn) (norm_nonneg _))

theorem original_for_rational (f : ℂ → ℂ) (p n : ℕ) (hf : IsPValent f p)
    (_normalized : IsNormalized f) (hn : p < n) (rat : DiskQuotient f p) :
    ‖coeff f n‖ ≤ goodmanBound f p n := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p from hf.one_le_p)
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast hn.le
  exact (mul_le_mul_iff_right₀ hp).mp ((mul_le_mul_of_nonneg_right hpn (norm_nonneg _)).trans
    (improved_goodman hf.one_le_p hn rat))

#print axioms GoodmanConjecture.RationalCoefficients.rational_weights
#print axioms GoodmanConjecture.RationalCoefficients.rational_moment
#print axioms GoodmanConjecture.RationalCoefficients.improved_goodman
#print axioms GoodmanConjecture.RationalCoefficients.original_for_rational
end GoodmanConjecture.RationalCoefficients
