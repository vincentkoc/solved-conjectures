import Green87IntegerExponentialRelations

/-! The transcendental base for the finite exponential polynomials follows
from the pinned analytic approximation at the integers. -/

namespace Green87TranscendentalPoissonBase

open Polynomial Finset Green87IntegerExponentialRelations

theorem series (Q : ℤ[X]) : aeval (Complex.exp 1) Q =
    ∑ i ∈ range (Q.natDegree+1), (Q.coeff i:ℂ)*Complex.exp (i:ℂ) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X]
  apply sum_congr rfl
  intro i _
  rw [←Complex.exp_nat_mul]; simp

theorem complex_exp_one : Transcendental ℤ (Complex.exp 1) := by
  rintro ⟨P,ne,eq⟩
  obtain ⟨Q,fact,nondiv⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 0
  simp only [map_zero,sub_zero] at fact nondiv
  have nonzero : Q.coeff 0 ≠ 0 := fun h => nondiv (X_dvd_iff.mpr h)
  rw [fact,map_mul,map_pow,aeval_X] at eq
  have cancel := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero 1))
  let S := (range (Q.natDegree+1)).erase 0
  have positive (i : ℕ) (hi : i∈S) : 0 < i := Nat.pos_of_ne_zero (ne_of_mem_erase hi)
  apply no_relation S positive _ nonzero Q.coeff
  rw [series] at cancel
  have existsZero : 0∈range (Q.natDegree+1) := mem_range.mpr (by omega)
  rw [←add_sum_erase _ _ existsZero] at cancel
  simpa only [Nat.cast_zero,Complex.exp_zero,mul_one] using cancel

theorem real_exp_one : Transcendental ℚ (Real.exp 1) := by
  intro h
  have hz := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h
  have hc := hz.algHom (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  change IsAlgebraic ℤ ((Real.exp 1:ℝ):ℂ) at hc
  rw [Complex.ofReal_exp,Complex.ofReal_one] at hc
  exact complex_exp_one hc

theorem base {L : ℕ} (positive : 0 < L) : Transcendental ℚ (Real.exp (-(1/(L:ℝ)))) := by
  intro h
  have hL : (L:ℝ)≠0 := by exact_mod_cast positive.ne'
  have pow := h.inv.pow L
  apply real_exp_one
  convert! pow using 1
  rw [←Real.exp_neg,←Real.exp_nat_mul,neg_neg]
  congr 1; field_simp

end Green87TranscendentalPoissonBase

#print axioms Green87TranscendentalPoissonBase.series
#print axioms Green87TranscendentalPoissonBase.complex_exp_one
#print axioms Green87TranscendentalPoissonBase.real_exp_one
#print axioms Green87TranscendentalPoissonBase.base
