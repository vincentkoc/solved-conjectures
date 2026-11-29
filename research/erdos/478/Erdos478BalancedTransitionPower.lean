import Erdos478ThreeAlphabetArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The incidence exponent for balanced input and output alphabets -/
namespace Erdos478.MixedTransitions
noncomputable section

private theorem cube_side (b c : ℕ) (h : b≤c^2) : (b^2)^3≤(b*c)^4 := by
  calc (b^2)^3 = b^4*b^2 := by ring
       _ ≤ b^4*(c^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
       _ = _ := by ring

theorem balanced_power {a b c t I : ℕ} (hb : 0<b) (hc : 0<c)
    (bc : b≤c^2) (cb : c≤b^2) (ht : t^2≤a*(b*c+2*I))
    (inc : (I:ℝ)≤3*(((b:ℝ)*c)^2)^((2:ℝ)/3)+(b:ℝ)^2+(c:ℝ)^2) :
    t^6≤1331*a^3*b^4*c^4 := by
  let q := ((b:ℝ)*c)^((1:ℝ)/3)
  have hq : 0≤q := Real.rpow_nonneg (by positivity) _
  have cube : q^3=(b:ℝ)*c := by
    simpa [q] using (Real.rpow_mul_natCast (by positivity : (0:ℝ)≤(b:ℝ)*c) ((1:ℝ)/3) 3).symm
  have one : 1≤q := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hq (by decide : 3≠0)).mp
    rw [one_pow,cube]
    exact_mod_cast (Nat.mul_pos hb hc)
  have side (v : ℕ) (h : (v^2)^3≤(b*c)^4) : (v:ℝ)^2≤q^4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
    calc ((v:ℝ)^2)^3 ≤ ((b:ℝ)*c)^4 := by exact_mod_cast h
         _ = (q^4)^3 := by rw [←cube];ring
  have hp : (((b:ℝ)*c)^2)^((2:ℝ)/3)=q^4 := by
    rw [←cube,show (q^3)^2=(q^2)^3 by ring,←Real.rpow_natCast (q^2) 3,
      ←Real.rpow_mul (sq_nonneg q)]
    norm_num
    ring
  have hI : (I:ℝ)≤5*q^4 := by
    rw [hp] at inc
    linarith only [inc,side b (cube_side b c bc),side c (by simpa only [Nat.mul_comm c b] using cube_side c b cb)]
  have hbc : (b:ℝ)*c≤q^4 := cube ▸ pow_le_pow_right₀ one (by decide : 3≤4)
  have ht' : (t:ℝ)^2≤(a:ℝ)*((b:ℝ)*c+2*I) := by exact_mod_cast ht
  have h2 : (t:ℝ)^2≤(a:ℝ)*(11*q^4) :=
    ht'.trans (mul_le_mul_of_nonneg_left (by linarith only [hbc,hI]) (by positivity))
  have h6 := pow_le_pow_left₀ (sq_nonneg (t:ℝ)) h2 3
  have hrewrite : ((a:ℝ)*(11*q^4))^3=1331*(a:ℝ)^3*((b:ℝ)*c)^4 := by rw [←cube];ring
  rw [hrewrite] at h6
  have last : (t:ℝ)^6≤1331*(a:ℝ)^3*(b:ℝ)^4*(c:ℝ)^4 := by linarith only [h6]
  exact_mod_cast last

#print axioms balanced_power
end
end Erdos478.MixedTransitions
