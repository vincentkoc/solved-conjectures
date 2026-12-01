import Green51CubeCoverageDeviation

/-! # Uniform concentration for candidate roots at the square-root scale -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

theorem scaled_slice_tail {n s u : ℕ} {q C η : ℝ} (qp : 0 < q) (cp : 1 ≤ C) (ep : 0 < η)
    (qsize : q^2 ≤ (Fintype.card (Cube n) : ℝ)) (room : 4*s ≤ Fintype.card (Cube n))
    (sample : (s : ℝ) ≤ C*q) (small : 8*η*C^3 ≤ exp (-(C^2))) (step : η*C ≤ 1)
    (holes : 4*((u : ℝ)+1) ≤ exp (-(C^2))*(Fintype.card (Cube n) : ℝ)) :
    ((almost_full n s u).card : ℝ)/(Green51UniformSliceSpectrum.slice n s).card ≤
      2*exp (-(η*exp (-(C^2))/8)*q) := by
  let N : ℝ := Fintype.card (Cube n)
  let a := exp (-(C^2))
  let t := η/q
  let τ := N*a/4
  have ap : 0 < a := exp_pos _
  have a1 : a ≤ 1 := by simpa only [exp_zero] using (exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg C)))
  have tpos : 0 ≤ t := (div_pos ep qp).le
  have cn : 0 ≤ C := by linarith
  have sn : 0 ≤ (s : ℝ) := by positivity
  have cut : t*(s : ℝ) ≤ η*C := by
    calc _ ≤ t*(C*q) := mul_le_mul_of_nonneg_left sample tpos
         _ = _ := by dsimp [t];field_simp
  have size : (s : ℝ)^2 ≤ C^2*N := by
    calc _ ≤ (C*q)^2 := pow_le_pow_left₀ sn sample _
         _ = C^2*q^2 := mul_pow ..
         _ ≤ _ := mul_le_mul_of_nonneg_left qsize (sq_nonneg _)
  have trunc : ((Fintype.card (Cube n)-1 : ℕ) : ℝ)=N-1 := by
    rw [Nat.cast_sub (by exact Fintype.card_pos : 1 ≤ Fintype.card (Cube n)),Nat.cast_one]
  have h := almost_full_tail (u := u) (K := C^2) (t := t) (τ := τ) room size tpos (cut.trans step) (by
    rw [trunc];change N*a/4+u ≤ (N-1)*a
    change 4*((u : ℝ)+1) ≤ a*N at holes
    nlinarith only [holes,a1,Nat.cast_nonneg (α := ℝ) u])
  apply h.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  have quad : (s : ℝ)*(t*s)^2 ≤ C*q*(η*C)^2 :=
    mul_le_mul sample (pow_le_pow_left₀ (mul_nonneg tpos sn) cut _) (sq_nonneg _) (mul_nonneg cn qp.le)
  have gain : η*q*a/4 ≤ t*τ := by
    calc _ = t*(q^2*a/4) := by dsimp [t];field_simp <;> ring
         _ ≤ t*τ := mul_le_mul_of_nonneg_left
           (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right qsize ap.le) (by norm_num)) tpos
  have loss : C*q*(η*C)^2 ≤ η*q*a/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left small (mul_nonneg ep.le qp.le)]
  change (s : ℝ)*(t*s)^2-t*τ ≤ -(η*a/8)*q
  nlinarith only [quad,gain,loss]

end Green51MaskApproximation

#print axioms Green51MaskApproximation.scaled_slice_tail
