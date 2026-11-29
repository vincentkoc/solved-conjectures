import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Clearing the fractional exponent in the factorial transition estimate -/
namespace Erdos478.TransitionIncidences
noncomputable section

theorem numeric_power (a t I : ℕ) (ha : 1≤a) (hT : t^2≤a*(a^2+2*I))
    (hI : (I:ℝ)≤3*((a:ℝ)^4)^((2:ℝ)/3)+2*(a:ℝ)^2) : t^6≤1331*a^11 := by
  let z := (a:ℝ)^((1:ℝ)/3)
  have nz : 0≤z := Real.rpow_nonneg (by positivity) _
  have cube : z^3=(a:ℝ) := by
    simpa [z] using (Real.rpow_mul_natCast (by positivity : (0:ℝ)≤a) ((1:ℝ)/3) 3).symm
  have one : 1≤z := by
    by_contra! h
    have lt := pow_lt_pow_left₀ h nz (by decide : 3≠0)
    rw [cube,one_pow] at lt
    exact lt.not_ge (by exact_mod_cast ha)
  have power : ((a:ℝ)^4)^((2:ℝ)/3)=z^8 := by
    rw [←cube,show (z^3)^4=(z^4)^3 by ring,←Real.rpow_natCast (z^4) 3,
      ←Real.rpow_mul (pow_nonneg nz 4)]
    norm_num
    ring
  have six : z^6≤z^8 := pow_le_pow_right₀ one (by decide)
  have t2 : (t:ℝ)^2≤(a:ℝ)*((a:ℝ)^2+2*I) := by exact_mod_cast hT
  have i8 : (I:ℝ)≤5*z^8 := by rw [power,←cube] at hI;nlinarith only [hI,six]
  have t11 : (t:ℝ)^2≤11*z^11 := by
    apply t2.trans
    rw [←cube]
    calc _ ≤ z^3*(z^8+2*(5*z^8)) := by
               gcongr
               calc (z^3)^2 = z^6 := by ring
                    _ ≤ _ := six
         _ = _ := by ring
  have cubed := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(t:ℝ)^2) t11 3
  have final : (t:ℝ)^6≤1331*(a:ℝ)^11 := by rw [←cube];nlinarith only [cubed]
  exact_mod_cast final

#print axioms numeric_power
end
end Erdos478.TransitionIncidences
