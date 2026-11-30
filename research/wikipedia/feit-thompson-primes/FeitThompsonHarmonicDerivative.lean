import FeitThompsonTruncatedPole

/-! # Integrating a finite prime sum in the exponent -/

open Finset Real CunninghamChain.PrimeMass
namespace FeitThompsonPrimeConjecture.PrimeRows

open scoped Classical in
noncomputable def discounted (A : Set ℕ) (z : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ range (z+1), if n.Prime ∧ n∈A then (n:ℝ)^(-(1+t)) else 0

theorem discounted_deriv (A : Set ℕ) (z : ℕ) (t : ℝ) :
    HasDerivAt (discounted A z) (-partialLog A z t) t := by
  classical
  unfold discounted
  rw [partialLog,←sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro n hn
  by_cases h : n.Prime ∧ n∈A
  · simp only [h.1,h.2,and_self,ite_true,weight]
    have np : (0:ℝ)<n := by exact_mod_cast h.1.pos
    have D := HasDerivAt.const_rpow np (((hasDerivAt_id t).const_add 1).neg)
    change HasDerivAt (fun x : ℝ => (n:ℝ)^(-(1+x)))
      (log n * (-1) * (n:ℝ)^(-(1+t))) t at D
    simpa only [mul_neg_one,neg_mul,rpow_neg np.le,div_eq_mul_inv] using D
  · simp [h,weight,hasDerivAt_const]

theorem partial_pole_lower {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) :
    ∃ C B : ℝ, 0≤C ∧ 0≤B ∧ ∀ z : ℕ, 1<z → ∀ t : ℝ, 0<t → t≤1 →
      (m.totient:ℝ)⁻¹/t-C-B/(t^2*log z) ≤ partialLog {n | (n:ZMod m)=a} z t := by
  obtain ⟨C,cn,hC⟩ := bounded_prime_pole a ha
  let c := (m.totient:ℝ)⁻¹
  have c0 : 0≤c := inv_nonneg.mpr (Nat.cast_nonneg _)
  let A := {n : ℕ | (n:ZMod m)=a}
  refine ⟨C,2*(2*c+C),cn,by positivity,?_⟩
  intro z hz t ht ht'
  have lb := (abs_le.mp (hC (1+t) (by linarith) (by linarith))).1
  have ub := (abs_le.mp (hC (1+t/2) (by linarith) (by linarith))).2
  simp only [add_sub_cancel_left] at lb ub
  have M := truncated_mass A hz ht
  have lg : 0<log (z:ℝ) := log_pos (by exact_mod_cast hz)
  have u : mass A (1+t/2) ≤ (2*c+C)/t := by
    apply (le_div_iff₀ ht).mpr
    change mass A (1+t/2)-c/(t/2)≤C at ub
    have e : c/(t/2)*t=2*c := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_right ub ht.le,mul_le_mul_of_nonneg_left ht' cn,e]
  have M' := M.trans (add_le_add_right (mul_le_mul_of_nonneg_left u (by positivity : 0≤2/(t*log z))) (partialLog A z t))
  have eq : 2/(t*log z)*((2*c+C)/t)=2*(2*c+C)/(t^2*log z) := by ring
  rw [eq] at M'
  change -C ≤ mass A (1+t)-c/t at lb
  linarith

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.discounted_deriv
#print axioms FeitThompsonPrimeConjecture.PrimeRows.partial_pole_lower
