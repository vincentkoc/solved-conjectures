import BunyakovskyLogarithmicBrun

/-! # Absorbing the Brun remainder at a power of the interval length -/

open Finset Real CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

/-- A level covered by the sieve budget gives the full logarithmic lower
count. The constants in this estimate are independent of the root sets. -/
theorem level_survivor_count (B : (p : ℕ) → Finset (ZMod p)) (d H N J : ℕ)
    (hH : 1 < H) (hD : 4*d^2 ≤ H) (h2 : 2*d ≤ H)
    (few : ∀ p, p.Prime → H < p → (B p).card ≤ d)
    (large : Real.exp 4 ≤ (level H J : ℝ))
    (budget : (level H J)^(291*d+32) ≤ N) :
    (N:ℝ) ≤ 8*(Real.exp 4*(1+Real.log (N+1)))^d*(survivors B N H J).card := by
  let Z := level H J
  let D := (exp 4*(1+log ((Z:ℝ)+1)))^d
  let E := ((J:ℝ)+1)*(Z:ℝ)^(8*(36*d)+28)
  let S : ℝ := (survivors B N H J).card
  have hZ : 2 ≤ Z := hH.trans_le (by
    simpa only [Z,level,pow_zero,pow_one] using (level_mono (by omega : 0 < H)) (Nat.zero_le J))
  have z : (2:ℝ) ≤ Z := by exact_mod_cast hZ
  have lpos : 0 ≤ log ((Z:ℝ)+1) := log_nonneg (by linarith)
  have den : 0 < 1+log ((Z:ℝ)+1) := by linarith
  have dpos : 0 < D := pow_pos (mul_pos (exp_pos _) den) _
  have inv : (exp (-4)/(1+log ((Z:ℝ)+1)))^d = 1/D := by
    rw [exp_neg,div_pow]; dsimp only [D]; rw [mul_pow,inv_pow]; field_simp
  have finite := logarithmic_brun B d H N J hH hD h2 few
  change (N:ℝ)*(exp (-4)/(1+log ((Z:ℝ)+1)))^d/4 ≤ S+E at finite
  rw [inv] at finite
  have base : (N:ℝ) ≤ 4*D*(S+E) := by
    calc
      _ = (4*D)*((N:ℝ)*(1/D)/4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left finite (by positivity)
  have jZ : J+1 ≤ Z := (Nat.lt_two_pow_self (n:=J)).trans_le
    ((Nat.lt_two_pow_self (n:=2^J)).le.trans (Nat.pow_le_pow_left hH _))
  have hE : E ≤ (Z:ℝ)^(8*(36*d)+29) := by
    dsimp only [E]; rw [pow_succ _ (8*(36*d)+28),mul_comm ((Z:ℝ)^_)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast jZ) (by positivity)
  have logb := log_le_sub_one_of_pos (by linarith : 0 < (Z:ℝ)+1)
  have denb : 1+log ((Z:ℝ)+1) ≤ (Z:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr z) (by linarith : (0:ℝ)≤Z)]
  have hD' : D ≤ (Z:ℝ)^(3*d) := by
    rw [pow_mul]; apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le den.le)
    calc
      _ ≤ (Z:ℝ)*(Z:ℝ)^2 := mul_le_mul large denb den.le (by linarith)
      _ = _ := by ring
  have eight : (8:ℝ) ≤ (Z:ℝ)^3 := by calc
    (8:ℝ) = 2^3 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) z 3
  have error : 8*D*E ≤ N := by
    calc
      _ ≤ ((Z:ℝ)^3*(Z:ℝ)^(3*d))*(Z:ℝ)^(8*(36*d)+29) :=
        mul_le_mul (mul_le_mul eight hD' dpos.le (by positivity)) hE (by dsimp [E]; positivity) (by positivity)
      _ = (Z:ℝ)^(291*d+32) := by rw [←pow_add,←pow_add]; congr 1; omega
      _ ≤ _ := by exact_mod_cast budget
  have small : (N:ℝ) ≤ 8*D*S := by nlinarith only [base,error]
  have zn : Z ≤ N := (Nat.le_self_pow (by omega : 291*d+32 ≠ 0) Z).trans budget
  apply small.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤8)
  apply pow_le_pow_left₀ (mul_nonneg (exp_pos _).le den.le)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply add_le_add_right
  exact log_le_log (by linarith) (by exact_mod_cast Nat.succ_le_succ zn)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.level_survivor_count
