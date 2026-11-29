import Green51MedianPopulationScales

/-! # Stability of the effective denominator under a quadratic error -/

open scoped Pointwise

namespace Green51PartitionConcentration

theorem reciprocal_stability {N d M T : ℝ} (hp : 0 < N) (hd : 68 ≤ d)
    (pop : N ≤ 2*d*M) (margin : |T-M| ≤ 17*N/d^2) :
    0 < T ∧ |N/(2*T)-N/(2*M)| ≤ 68 := by
  have dp : 0 < d := by linarith
  have low : N/(2*d) ≤ M := (div_le_iff₀ (by positivity)).mpr (by linarith only [pop])
  have err : 17*N/d^2 ≤ N/(4*d) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd (show 0≤N*d by positivity)]
  have twice : N/(2*d)=2*(N/(4*d)) := by ring
  have tlo : N/(4*d) ≤ T := by linarith only [(abs_le.mp margin).1,low,err,twice]
  have tp : 0 < T := (show 0<N/(4*d) by positivity).trans_le tlo
  have mp : 0 < M := (show 0<N/(2*d) by positivity).trans_le low
  have prod := mul_le_mul tlo low (show 0≤N/(2*d) by positivity) tp.le
  have eq : N/(2*T)-N/(2*M) = N*(M-T)/(2*(T*M)) := by field_simp <;> ring
  refine ⟨tp,?_⟩
  rw [eq,abs_div,abs_mul,abs_of_pos hp,abs_sub_comm M T,abs_of_pos (by positivity : 0<2*(T*M))]
  apply (div_le_iff₀ (by positivity)).mpr
  calc N*|T-M| ≤ N*(17*N/d^2) := mul_le_mul_of_nonneg_left margin hp.le
       _ = 68*(2*(N/(4*d)*(N/(2*d)))) := by ring
       _ ≤ _ := by linarith only [prod]

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.reciprocal_stability
