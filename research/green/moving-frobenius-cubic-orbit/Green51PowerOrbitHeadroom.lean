import Green51FrobeniusPowerScale

/-! # sharp exponent headroom for a growing family of output bits -/

open scoped Pointwise

open Real

namespace Green51FrobeniusCubicOrbit

theorem square_root_index {m s : ℕ} (e : ℕ) (hm : 0 < m) (room : 2*s+6*Nat.sqrt m ≤ m) :
    (Nat.gcd (degree e) (2^m-1):ℝ)*(2:ℝ)^s ≤ sqrt ((2:ℝ)^m) := by
  have idx : Nat.gcd (degree e) (2^m-1) ≤ 2^(3*Nat.sqrt m) := by
    calc _ ≤ 6^(Nat.sqrt m) := by rw [Nat.gcd_comm]; exact exponent_gcd m (e+2) hm (by omega)
         _ ≤ 8^(Nat.sqrt m) := Nat.pow_le_pow_left (by decide) _
         _ = _ := (pow_mul 2 3 (Nat.sqrt m)).symm
  have cast : (Nat.gcd (degree e) (2^m-1):ℝ) ≤ (2:ℝ)^(3*Nat.sqrt m) := by exact_mod_cast idx
  have power : (2:ℝ)^(3*Nat.sqrt m)*(2:ℝ)^s ≤ sqrt ((2:ℝ)^m) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [←pow_add,←pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  exact le_trans (mul_le_mul_of_nonneg_right cast (by positivity)) power

theorem budget {m s : ℕ} (e : ℕ) (hm : 0 < m) (room : 2*s+6*Nat.sqrt m ≤ m) :
    penalty (2^m) (Nat.gcd (degree e) (2^m-1)) ≤ 2/(2:ℝ)^s := by
  have idx := square_root_index e hm room
  have qpos : (0:ℝ)<2^m := by positivity
  have qr := Real.sq_sqrt qpos.le
  have small : (2:ℝ)^s ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold penalty
  push_cast
  apply (div_le_div_iff₀ qpos (by positivity)).mpr
  have prod := mul_le_mul_of_nonneg_right idx (Real.sqrt_nonneg ((2:ℝ)^m))
  nlinarith

theorem row_loss {m k : ℕ} (room : 2*(k+3)+6*Nat.sqrt m ≤ m) :
    1/((2:ℝ)^m-1)+2/(2:ℝ)^(k+3)<1/(2:ℝ)^k := by
  have high : (2:ℝ)^(k+3) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at high ⊢
  have pos : (0:ℝ)<2^k := by positivity
  have lo : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have den : (0:ℝ)<2^m-1 := by norm_num at high;linarith
  have h : 1/((2:ℝ)^m-1) ≤ 1/(2*(2:ℝ)^k) := by
    apply one_div_le_one_div_of_le (by positivity)
    norm_num at high;linarith
  calc _ ≤ 1/(2*(2:ℝ)^k)+2/(2^k*2^3) := by linarith only [h]
       _ < _ := by field_simp;linarith

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.square_root_index
#print axioms Green51FrobeniusCubicOrbit.budget
#print axioms Green51FrobeniusCubicOrbit.row_loss
