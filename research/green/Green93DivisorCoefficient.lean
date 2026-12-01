import Green93ResultantProduct

/-! The period-free coefficient and its multiplicative resultant defect. -/

open Polynomial
open Green93RemainderDiscriminant Green93PeriodRemainderTable Green93ResultantProduct

namespace Green93DivisorCoefficient

noncomputable def coefficient (f : ℤ[X]) : ℝ :=
  Real.sqrt |(f.discr : ℝ)| * ((2 : ℝ) / Real.pi) ^ ((f.natDegree : ℝ) / 2)

theorem cancel_period (f : ℤ[X]) {m : ℕ} (hm : 0 < m) {G : ℝ}
    (h : |(f.discr : ℝ)| * G = (m : ℝ)^f.natDegree) :
    (((2*m : ℕ) : ℝ)/Real.pi)^((f.natDegree : ℝ)/2) / Real.sqrt G = coefficient f := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : 0 < |(f.discr : ℝ)| * G := h.symm ▸ pow_pos hm' _
  have hG : 0 < G := pos_of_mul_pos_right hb (abs_nonneg _)
  have hr : Real.sqrt |(f.discr : ℝ)| * Real.sqrt G = (m : ℝ)^((f.natDegree : ℝ)/2) := by
    rw [← Real.sqrt_mul (abs_nonneg _), h, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hm'.le]
    congr 1
    ring
  have hs : ((2*m : ℕ) : ℝ) / Real.pi = (2 / Real.pi) * (m : ℝ) := by push_cast; ring
  rw [hs, Real.mul_rpow (by positivity) hm'.le, div_eq_iff (Real.sqrt_pos.mpr hG).ne', ← hr]
  unfold coefficient
  ring

theorem gram_coefficient {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {m : ℕ} (hm : 0 < m) (hp : f ∣ X^m-1) :
    (((2*m : ℕ) : ℝ)/Real.pi)^((f.natDegree : ℝ)/2) /
      Real.sqrt (((table f m)*(table f m).transpose).det : ℝ) = coefficient f := by
  apply cancel_period f hm
  exact_mod_cast determinant hf hd hm hp

theorem positive {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {m : ℕ} (hm : 0 < m) (hp : f ∣ X^m-1) : 0 < coefficient f := by
  have H := determinant hf hd hm hp
  have h : f.discr ≠ 0 := by
    intro e
    rw [e, abs_zero, zero_mul] at H
    exact (pow_ne_zero _ (by exact_mod_cast hm.ne' : (m:ℤ)≠0)) H.symm
  apply mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr (by exact_mod_cast h))) (Real.rpow_pos_of_pos (by positivity) _)

theorem product {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 0 < f.natDegree) (he : 0 < g.natDegree) :
    coefficient (f*g) = |(f.resultant g : ℝ)| * coefficient f * coefficient g := by
  have h : |((f*g).discr : ℝ)| = |(f.discr : ℝ)| * |(g.discr : ℝ)| * |(f.resultant g : ℝ)|^2 := by
    exact_mod_cast abs_discr_mul hf hg hd he
  simp only [coefficient, h, Real.sqrt_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (abs_nonneg _), natDegree_mul hf.ne_zero hg.ne_zero,
    Nat.cast_add, add_div, Real.rpow_add (by positivity : 0 < (2:ℝ)/Real.pi)]
  ring

end Green93DivisorCoefficient
