import CunninghamJonesResidualDenominators

/-! A polynomial vanishing simply at a residue class gives the same dyadic radius as its lift. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem radius_above_half {r : ℝ} (nonneg : 0≤r) {e : ℕ} (more : 1<e)
    (value : r^e=(2:ℝ)⁻¹) : (2:ℝ)⁻¹<r := by
  by_contra! le
  have cmp := pow_le_pow_left₀ nonneg le e
  have lt := pow_lt_pow_right_of_lt_one₀ (show (0:ℝ)<2⁻¹ by norm_num)
    (show (2:ℝ)⁻¹<1 by norm_num) more
  rw [value] at cmp
  norm_num at lt
  linarith

theorem simple_residual_lift_radius {z : Dyadic} (zp : ‖z‖≤1) {e : ℕ} (more : 1<e) {g : Binary}
    (detect : ∀ W : ℤ[X], ‖atRoot z W‖<1 ↔ g∣W.map (reduction 1))
    {A : ℤ[X]} {V : Binary} (prod : A.map (reduction 1)=g*V) (cop : ¬g∣V)
    (value : ‖atRoot z A‖^e=(2:ℝ)⁻¹) : ‖atRoot z (residueLift g)‖^e=(2:ℝ)⁻¹ := by
  have big := radius_above_half (norm_nonneg _) more value
  have same : (residueLift g*residueLift V).map (reduction 1)=A.map (reduction 1) := by
    rw [Polynomial.map_mul,residueLift_spec,residueLift_spec,prod]
  have unit : ‖atRoot z (residueLift V)‖=1 := by
    apply le_antisymm (integral_eval zp _)
    by_contra! small
    exact cop ((congrArg (fun P : Binary => g∣P) (residueLift_spec V)).mp ((detect _).mp small))
  have eq := norm_eq_above_half zp same big
  rw [map_mul,norm_mul,unit,mul_one] at eq
  rwa [eq]

#print axioms simple_residual_lift_radius
end
end CunninghamChain.JonesFactorCounting
