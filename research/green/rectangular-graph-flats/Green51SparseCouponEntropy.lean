import Green51UnbalancedFlatEntropy
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Entropy of the labels omitted from the singleton blocks -/

open scoped Pointwise

namespace Green51RectangularGraphFlats

theorem complement_choices {k P t w : ℕ} (fill : P+t=2^k) (lo : t≤w) (hi : w≤2^k) :
    w.choose t≤2^(k*P) := by
  rw [←Nat.choose_symm lo]
  calc
    _ ≤ w^(w-t) := Nat.choose_le_pow ..
    _ ≤ (2^k)^(w-t) := Nat.pow_le_pow_left hi _
    _ ≤ (2^k)^P := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = _ := (pow_mul _ _ _).symm

theorem coupon_term {g k P t w : ℕ} (fill : P+t=2^k) (lo : t≤w) (hi : w≤2^k)
    (entropy : 16*(g+k*P)≤t) :
    (2:ℝ)^g*((w.choose t:ℝ)*(15/16:ℝ)^t)≤1 := by
  have count : (w.choose t:ℝ)≤2^(k*P) := by exact_mod_cast complement_choices fill lo hi
  have sub : (15/16:ℝ)^t ≤ (1/2:ℝ)^(g+k*P) := calc
    _ ≤ (15/16:ℝ)^(16*(g+k*P)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) entropy
    _ = ((15/16:ℝ)^16)^(g+k*P) := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (2:ℝ)^g*(2^(k*P)*(1/2)^(g+k*P)) := by gcongr
    _ = 1 := by rw [←mul_assoc,←pow_add,←mul_pow];norm_num

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.complement_choices
#print axioms Green51RectangularGraphFlats.coupon_term
