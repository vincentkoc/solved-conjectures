import Green51FrobeniusCubicGCD
import Green51FullPowerTraceMean

/-! # uniform decay of the power-trace error over all Frobenius exponents -/

open scoped Pointwise

open Filter Real
open scoped Topology

namespace Green51FrobeniusCubicOrbit

def degree (e : ℕ) : ℕ := 2^(e+2)-3

theorem degree_pos (e : ℕ) : 0 < degree e := by
  unfold degree
  have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ e+2 by omega)
  omega

theorem rank_spend (m e : ℕ) (hm : 144 ≤ m) : Nat.gcd (degree e) (2^m-1) ≤ 2^(m/4) := by
  have root : 12 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  have sq := Nat.sqrt_le m
  have big := Nat.mul_le_mul_right (Nat.sqrt m) root
  have enough : 3*Nat.sqrt m ≤ m/4 := by omega
  calc
    Nat.gcd (degree e) (2^m-1) ≤ 6^(Nat.sqrt m) := by
      rw [Nat.gcd_comm]; exact exponent_gcd m (e+2) (by omega) (by omega)
    _ ≤ 8^(Nat.sqrt m) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(3*Nat.sqrt m) := (pow_mul 2 3 (Nat.sqrt m)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) enough

theorem uniform_penalty {m e : ℕ} (hm : 144 ≤ m) :
    penalty (2^m) (Nat.gcd (degree e) (2^m-1)) ≤ 2/(2:ℝ)^(m/4) := by
  let a : ℝ := (2:ℝ)^(m/4)
  have ap : 0 < a := by dsimp [a]; positivity
  have qpos : (0:ℝ)<2^m := by positivity
  have root : a^2 ≤ sqrt ((2:ℝ)^m) := by
    apply (Real.le_sqrt (by positivity) qpos.le).mpr
    dsimp [a]
    rw [←pow_mul,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have bound : (Nat.gcd (degree e) (2^m-1):ℝ) ≤ a := by dsimp [a]; exact_mod_cast rank_spend m e hm
  have qr := Real.sq_sqrt qpos.le
  have a1 : 1 ≤ a := by dsimp [a]; exact one_le_pow₀ (by norm_num)
  have sr : 1 ≤ sqrt ((2:ℝ)^m) := by nlinarith [sq_nonneg (a-1)]
  unfold penalty
  push_cast
  apply (div_le_div_iff₀ qpos ap).mpr
  calc
    _ ≤ (a*sqrt (2^m:ℝ)+1)*a := by gcongr
    _ ≤ 2*2^m := by
      have h₁ := mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg ((2:ℝ)^m))
      have h₂ := mul_le_mul_of_nonneg_right root (show (0:ℝ) ≤ 1 by norm_num)
      nlinarith [sq_nonneg (a-1),mul_nonneg (sub_nonneg.mpr sr) (Real.sqrt_nonneg ((2:ℝ)^m))]

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.degree_pos
#print axioms Green51FrobeniusCubicOrbit.rank_spend
#print axioms Green51FrobeniusCubicOrbit.uniform_penalty
