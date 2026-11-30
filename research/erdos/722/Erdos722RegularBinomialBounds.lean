import Erdos722RegularSelfMatchRatio
import Mathlib.Data.Nat.Choose.Bounds

/-! Binomial denominators for arbitrary block sizes above the first nontrivial order. -/
namespace Erdos722.RegularPacking

theorem six_binomial_lower {v k : ℕ} (large : 6≤k) (space : k*(k-1)+1≤v) :
    ((3/5 : ℝ)*v)^6/720 ≤ ((v-k).choose k:ℝ) := by
  have small := Nat.mul_le_mul_left k (show 5≤k-1 by omega)
  have scaled : (3:ℝ)*v ≤ 5*((v-k+1-6:ℕ):ℝ) := by
    exact_mod_cast (by omega : 3*v≤5*(v-k+1-6))
  have root : (3/5 : ℝ)*v ≤ ((v-k+1-6:ℕ):ℝ) := by linarith
  calc
    _ ≤ ((v-k+1-6:ℕ):ℝ)^6/720 := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) root 6) (by norm_num)
    _ ≤ ((v-k).choose 6:ℝ) := by simpa [show Nat.factorial 6=720 by decide] using (Nat.pow_le_choose (α:=ℝ) 6 (v-k))
    _ ≤ _ := by exact_mod_cast choose_rank_mono large (by omega : k≤(v-k)/2)

theorem floor_self_bound {v : ℕ} (large : 31≤v) :
    15 / ((2*((v/2:ℕ):ℝ)-1)*(2*((v/2:ℕ):ℝ)-3)*(2*((v/2:ℕ):ℝ)-5)) ≤
      15 / (((v:ℝ)-2)*(v-4)*(v-6)) := by
  have hv : (31:ℝ)≤v := by exact_mod_cast large
  have gap : (v:ℝ)≤2*((v/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : v≤2*(v/2)+1)
  apply div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))

#print axioms six_binomial_lower
#print axioms floor_self_bound
end Erdos722.RegularPacking
