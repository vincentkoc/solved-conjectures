import Green39SampledCentreFloor

/-! # A finite mean estimate uniform in the number of affine templates -/

open Real Green39SampledCentreFloor Green39SampledHoleMeans
open scoped Classical

namespace Green39GrowingMean

private theorem room_budget {c k : ℝ} (cn : 0≤c) (large : 12*(c+1)^2 ≤ k) :
    k+4*(c+1)+k*(2*c)<k^2 ∧
    k*(4*(c+1))+k*(k-1)*c ≤ (c+1)*(k^2-k-4*(c+1)-k*(2*c)) := by
  have kp : 1 ≤ k := by nlinarith [sq_nonneg c]
  have kpos : 0<k := by linarith
  have strong : 12*(c+1)^2*k ≤ k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr large) kpos.le]
  have quad : 2*c^2+6*c+5 ≤ 8*(c+1)^2 := by nlinarith [sq_nonneg c]
  have endbudget := mul_le_mul_of_nonneg_right quad kpos.le
  have linear : 4*(c+1) ≤ 4*(c+1)*k :=
    le_mul_of_one_le_right (by positivity) kp
  have leftover : 4*(c+1)^2 ≤ 4*(c+1)^2*k :=
    le_mul_of_one_le_right (by positivity) kp
  constructor
  · have per : 1+2*c+4*(c+1)<12*(c+1)^2 := by nlinarith [sq_nonneg c]
    nlinarith only [linear,mul_lt_mul_of_pos_right per kpos,strong]
  · nlinarith only [endbudget,leftover,strong]

theorem growing_mean {G : Type*} [Fintype G] [AddCommGroup G] {c k : ℕ} (F : Fin c → G ≃ G)
    (large : 12*(c+1)^2 ≤ k) (order : k^2 ≤ Fintype.card G) :
    (3/4:ℝ)*exp (-(c:ℝ)-1) ≤ meanHoles F k/Fintype.card G := by
  have hr := room_budget (Nat.cast_nonneg c) (show 12*((c:ℝ)+1)^2 ≤ k by exact_mod_cast large)
  have room : k+4*(c+1)+k*(2*c)<k^2 := by exact_mod_cast hr.1
  have den : 0<(k:ℝ)^2-k-4*(c+1)-k*(2*c) := by linarith only [hr.1]
  have cost : exp (-(c:ℝ)-1) ≤ survival c (4*(c+1)) k := by
    unfold survival
    push_cast
    apply exp_le_exp.mpr
    apply (le_div_iff₀ den).mpr
    nlinarith only [hr.2]
  have fraction : (3/4:ℝ) ≤ 1-(c:ℝ)/(4*(c+1)) := by
    have pos : 0<(4:ℝ)*(c+1) := by positivity
    have div : (c:ℝ)/(4*(c+1)) ≤ 1/4 := (div_le_iff₀ pos).mpr (by linarith)
    linarith only [div]
  apply le_trans _ (mean_floor F (h:=4*(c+1)) (by omega) room order)
  push_cast
  exact mul_le_mul fraction cost (exp_pos _).le (by linarith only [fraction])

#print axioms growing_mean

end Green39GrowingMean
