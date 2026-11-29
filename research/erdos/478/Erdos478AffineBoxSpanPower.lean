import Erdos478AffineBoxDensity

/-! Convert the coefficient-volume criterion to the simple power of the
coordinate span that determines the subcritical regime. -/
namespace Erdos478.AffineEndpointSets
open Filter Topology Real
noncomputable section

theorem volume_le (r H : ℕ) :
    volume r H≤(r+2)^(r*(r+1))*(H^(r*(r+1))+1) := by
  rw [volume,coefficientBound,←pow_mul]
  by_cases zero : H=0
  · subst H
    simp only [Nat.mul_zero,Nat.zero_add,one_pow]
    exact Nat.mul_pos (pow_pos (by omega) _) (Nat.succ_pos _)
  · have cut : (r+1)*H+1≤(r+2)*H := by
      calc
        _≤(r+1)*H+H := Nat.add_le_add_left (by omega) _
        _=_ := by ring
    exact (Nat.pow_le_pow_left cut _).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem volume_subcritical (r : ℕ) (H : ℕ → ℕ)
    (h : Tendsto (fun p : ℕ => (H p:ℝ)^(r*(r+1))*log p/p) atTop (𝓝 0)) :
    CriticalErasures.Subcritical (fun p => volume r (H p)) := by
  apply CriticalErasures.subcritical_of_limit
  have logs : Tendsto (fun p : ℕ => log p/p) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C := (r+2)^(r*(r+1))
  have high := (h.add logs).const_mul (C:ℝ)
  rw [add_zero,mul_zero] at high
  apply squeeze_zero' _ _ high
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hp))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with p hp
    have cap : (volume r (H p):ℝ)≤(C:ℝ)*((H p:ℝ)^(r*(r+1))+1) := by exact_mod_cast volume_le r (H p)
    calc
      _≤(C*((H p:ℝ)^(r*(r+1))+1))*log p/p := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right cap (log_nonneg (by exact_mod_cast hp))) (Nat.cast_nonneg _)
      _=_ := by ring

#print axioms volume_le
#print axioms volume_subcritical
end
end Erdos478.AffineEndpointSets
