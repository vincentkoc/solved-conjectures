import Erdos722RegularBinomialBounds
import Erdos722RegularPackingEstimates

/-! Total forbidden mass for uniform linear systems with blocks of size at least six. -/
namespace Erdos722.RegularPacking

theorem six_packing_budget {v k b : ℕ} (large : 6≤k) (space : k*(k-1)+1≤v)
    (count : (b:ℝ)≤(v:ℝ)*(v-1)/30) :
    ((v-1:ℕ):ℝ)*((b.choose 2:ℝ)*(1/((v-k).choose k:ℝ)) +
      b*(15/(((v:ℝ)-2)*(v-4)*(v-6)))) < 1 := by
  have small := Nat.mul_le_mul_left k (show 5≤k-1 by omega)
  have hv : (31:ℝ)≤v := by exact_mod_cast (by omega : 31≤v)
  have vp : 0<(v:ℝ) := by linarith
  have bnd : (b:ℝ)≤(v:ℝ)^2/30 := by nlinarith
  have two : (b.choose 2:ℝ) ≤ (b:ℝ)^2/2 := by
    simpa [show Nat.factorial 2=2 by decide] using (Nat.choose_le_pow_div (α:=ℝ) 2 b)
  have numer : ((v:ℝ)-1)*(b.choose 2:ℝ) ≤ (v:ℝ)*(((v:ℝ)^2/30)^2/2) := by
    apply mul_le_mul (by linarith) _ (by positivity) vp.le
    exact two.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bnd 2) (by norm_num))
  have off : ((v:ℝ)-1)*(b.choose 2:ℝ)/((v-k).choose k:ℝ) ≤
      720/(1800*(3/5 : ℝ)^6*v) := by
    calc
      _ ≤ ((v:ℝ)*(((v:ℝ)^2/30)^2/2))/(((3/5 : ℝ)*v)^6/720) :=
        div_le_div₀ (by positivity) numer (by positivity) (six_binomial_lower large space)
      _ = _ := by field_simp; ring
  let s : ℝ := ((v:ℝ)-2)*(v-4)*(v-6)
  have sp : 0<s := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have diag : ((v:ℝ)-1)*(b*(15/s)) ≤ (v:ℝ)*(v-1)^2/(2*s) := by
    calc
      _ ≤ ((v:ℝ)-1)*((v*(v-1)/30)*(15/s)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right count (by positivity)) (by linarith)
      _ = _ := by field_simp; ring
  rw [Nat.cast_sub (by omega : 1≤v),Nat.cast_one]
  refine lt_of_le_of_lt ?_ (six_regular_cost hv)
  change ((v:ℝ)-1)*((b.choose 2:ℝ)*(1/((v-k).choose k:ℝ))+b*(15/s)) ≤ _
  rw [show 2*((v:ℝ)-2)*(v-4)*(v-6)=2*s by dsimp [s];ring]
  calc
    _ = ((v:ℝ)-1)*(b.choose 2:ℝ)/((v-k).choose k:ℝ)+((v:ℝ)-1)*(b*(15/s)) := by ring
    _ ≤ _ := add_le_add off diag

#print axioms six_packing_budget
end Erdos722.RegularPacking
