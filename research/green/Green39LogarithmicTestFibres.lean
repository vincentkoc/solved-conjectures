import Green39ContainerTailRates
import Green39ThreeSetScales

/-! # Uniform intersection control for logarithmic-growth test sets at critical density -/

open Real Filter Topology Green39ThreeSetScales Green39ContainerTailRates
open Green39UniformTestFibres Green39IndependentSliceProbability

namespace Green39LogarithmicTestFibres

theorem scales {k N n : ℕ} {z t : ℝ} (zz : 1≤z) (tt : 1000000≤t) (lin : z≤t)
    (poly : (3*z)^24*z≤t) (power : t^96=k) (size : (n:ℝ)≤k*z)
    (square : k*k≤N) (logs : log (N:ℝ)≤4*z) :
    (⌈z⌉₊+1)^12*n < (branch t)^12 ∧
    halfLevel t+halfLevel t≤k ∧ 0<branch t ∧ 0<halfLevel t ∧
    2*((((⌈z⌉₊+1)^(12+12)*n:ℕ):ℝ)*((k:ℝ)/N))^2 ≤ halfLevel t ∧
    (2*((12*branch t+1:ℕ):ℝ)+1)*log N+z ≤ (halfLevel t:ℝ)/2 := by
  have one : 1≤t := by linarith
  have tp : 0<t := zero_lt_one.trans_le one
  have zp := zero_lt_one.trans_le zz
  have kp : (0:ℝ)<k := power ▸ pow_pos tp _
  have np : (0:ℝ)<N := (mul_pos kp kp).trans_le (by exact_mod_cast square)
  have cz : ((⌈z⌉₊+1:ℕ):ℝ) ≤ 3*z := by
    have := Nat.ceil_lt_add_one zp.le
    push_cast
    linarith
  have b := rounded one 12
  have m := rounded one 24
  change t^12 ≤ (branch t:ℝ) ∧ (branch t:ℝ) ≤ 2*t^12 at b
  change t^24 ≤ (halfLevel t:ℝ) ∧ (halfLevel t:ℝ) ≤ 2*t^24 at m
  have volume : ((((⌈z⌉₊+1)^(12+12)*n:ℕ):ℝ)) ≤ k*t := by
    push_cast
    calc
      _ ≤ (3*z)^24*(k*z) := mul_le_mul (pow_le_pow_left₀ (by positivity) (by simpa using cz) _) size (by positivity) (by positivity)
      _ = k*((3*z)^24*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left poly kp.le
  have small : (⌈z⌉₊+1)^12*n ≤ (⌈z⌉₊+1)^(12+12)*n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 12≤12+12))
  have stop : ((⌈z⌉₊+1)^12*n:ℕ)<((branch t)^12:ℝ) := calc
    _ ≤ (k:ℝ)*t := (show (((⌈z⌉₊+1)^12*n:ℕ):ℝ)≤_ from by exact_mod_cast small).trans volume
    _ = t^97 := by rw [←power];ring
    _ < t^144 := pow_lt_pow_right₀ (by linarith) (by decide)
    _ = (t^12)^12 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) b.1 _
  have fit : (halfLevel t:ℝ)+halfLevel t≤k := by
    rw [←power]
    exact (show (halfLevel t:ℝ)+halfLevel t≤4*t^24 by linarith only [m.2]).trans
      (absorb one (by linarith : (4:ℝ)≤t) (by decide : 24<96))
  have rate : (k:ℝ)/N ≤ 1/k := (div_le_div_iff₀ np kp).mpr (by simpa using (show (k:ℝ)*k≤N by exact_mod_cast square))
  have cap : ((((⌈z⌉₊+1)^(12+12)*n:ℕ):ℝ))*((k:ℝ)/N)≤t := by
    calc
      _ ≤ ((k:ℝ)*t)*(1/k) := mul_le_mul volume rate (by positivity) (by positivity)
      _ = _ := by field_simp
  have bd : 2*((((⌈z⌉₊+1)^(12+12)*n:ℕ):ℝ)*((k:ℝ)/N))^2 ≤ halfLevel t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (by norm_num : (0:ℝ)≤2)).trans
      ((absorb one (by linarith : (2:ℝ)≤t) (by decide : 2<24)).trans m.1)
  have cost : (2*((12*branch t+1:ℕ):ℝ)+1)*log N+z ≤ (halfLevel t:ℝ)/2 := by
    have g := one_le_pow₀ one (n:=12)
    have a : 2*((12*branch t+1:ℕ):ℝ)+1 ≤ 51*t^12 := by push_cast;linarith only [b.2,g]
    have h := mul_le_mul a (logs.trans (by linarith : 4*z≤4*t)) (log_nonneg (by exact_mod_cast (show 1≤N by exact_mod_cast (show 0<N by exact_mod_cast np)))) (by positivity)
    have zbound : z≤t^13 := lin.trans (by simpa using pow_le_pow_right₀ one (by decide : 1≤13))
    have save := absorb one (by linarith : (410:ℝ)≤t) (by decide : 13<24)
    rw [show 51*t^12*(4*t)=204*t^13 by ring] at h
    linarith only [h,zbound,save,m.1]
  exact ⟨by exact_mod_cast stop,by exact_mod_cast fit,by exact_mod_cast (pow_pos tp 12).trans_le b.1,
    by exact_mod_cast (pow_pos tp 24).trans_le m.1,bd,cost⟩

#print axioms scales

end Green39LogarithmicTestFibres
