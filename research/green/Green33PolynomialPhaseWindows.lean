import Green33PolynomialBlockCounts

/-! A degree bound on the number of good samples in a block, uniform
when the allowed numerator error grows with the polynomial scale. -/
namespace Green33PolynomialBudgets
open Finset Polynomial
open scoped Classical

/-- A polynomial with natural coefficients dominates its highest monomial. -/
theorem power_le_eval (P:ℕ[X]) (non:P≠0) (n:ℕ) : n^P.natDegree≤P.eval n := by
  have pos:1≤P.coeff P.natDegree:=by rw [coeff_natDegree];exact Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr non)
  rw [eval_eq_sum_range]
  calc
    _ ≤ P.coeff P.natDegree*n^P.natDegree := by simpa using Nat.mul_le_mul_right (n^P.natDegree) pos
    _ ≤ _ := single_le_sum (f:=fun i=>P.coeff i*n^i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self _))

/-- Convert a prescribed accuracy into a linear threshold on the Fourier
scale, uniformly in the allowed error. -/
theorem amplitude_cutoff (J:ℕ) {δ:ℝ} (dp:0<δ) :
    ∃ C:ℕ,0<C ∧ ∀ H x:ℕ,C*(H+1)≤x → (J:ℝ)*(((H:ℝ)+6)/2)/(x:ℝ)<δ := by
  obtain ⟨C,large⟩:=exists_nat_gt (3*(J:ℝ)/δ+1)
  have cp:0<C:=by
    by_contra! h;have eq:C=0:=by omega
    rw [eq,Nat.cast_zero] at large
    linarith only [large,show 0≤3*(J:ℝ)/δ by positivity]
  have mass:3*(J:ℝ)<δ*C:=by
    have lt:3*(J:ℝ)/δ<C:=by linarith
    have mul:=(div_lt_iff₀ dp).mp lt
    linarith
  refine ⟨C,cp,fun H x high=>?_⟩
  have fit:(C:ℝ)*((H:ℝ)+1)≤(x:ℝ):=by exact_mod_cast high
  have vp:0<(x:ℝ):=by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos cp (Nat.succ_pos H)) high)
  have shr:(J:ℝ)*(((H:ℝ)+6)/2)/(x:ℝ)<δ:=by
    apply (div_lt_iff₀ vp).mpr
    have lhs:(J:ℝ)*(((H:ℝ)+6)/2)≤3*J*((H:ℝ)+1):=by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_nonneg (α:=ℝ) H)]
    exact lhs.trans_lt ((mul_lt_mul_of_pos_right mass (by positivity : 0<(H:ℝ)+1)).trans_le
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left fit dp.le))
  exact shr

#print axioms power_le_eval
#print axioms amplitude_cutoff
end Green33PolynomialBudgets
