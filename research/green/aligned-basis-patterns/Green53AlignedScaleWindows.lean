import Green53SyndromeBoxProfile
import Mathlib.Data.Nat.Sqrt

/-! # From exact central layers to windows of square-root width -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows

def cutoff (m n : ℕ) := 2*(m+1)*(n.sqrt+1)

theorem cutoff_large (m n : ℕ) : 0<cutoff m n ∧ 2*m*n≤(cutoff m n)^2 := by
  constructor
  · dsimp [cutoff]; positivity
  · have h := (Nat.lt_succ_sqrt' n).le
    calc
      _ ≤ 2*m*(n.sqrt+1)^2 := Nat.mul_le_mul_left _ h
      _ ≤ (2*(m+1))^2*(n.sqrt+1)^2 := Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (m^2)])
      _ = _ := by simp [cutoff,mul_pow]

theorem central_cost_bound (m n : ℕ) :
    small_box_cost m (cutoff m n) 1 ≤ 4*2^(2^m)*(4*(m+1)+1)^m*(n.sqrt+1)^m := by
  have box : 2*cutoff m n/1+1 ≤ (4*(m+1)+1)*(n.sqrt+1) := by
    dsimp [cutoff]; simp only [Nat.div_one]; nlinarith
  calc
    _ ≤ 2^(2^m)*(4*((4*(m+1)+1)*(n.sqrt+1))^m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left box _))
    _ = _ := by rw [mul_pow]; ring

theorem scaled_cost_bound (m n L : ℕ) (lp : 0<L) :
    small_box_cost m (cutoff m n) ((n.sqrt+1)/L+1) ≤ 4*2^(2^m)*(4*(m+1)*L+1)^m := by
  let k := n.sqrt+1
  let w := k/L+1
  have wp : 0<w := Nat.zero_lt_succ _
  have prod : k ≤ L*w := by
    have h := Nat.mod_add_div k L
    have less := Nat.mod_lt k lp
    dsimp [w]; rw [Nat.mul_add,Nat.mul_one]; omega
  have upper : 2*cutoff m n ≤ (4*(m+1)*L)*w := by
    change 2*(2*(m+1)*k) ≤ _
    calc
      _ = 4*(m+1)*k := by ring
      _ ≤ 4*(m+1)*(L*w) := Nat.mul_le_mul_left _ prod
      _ = _ := by ring
  have d : 2*cutoff m n/w ≤ 4*(m+1)*L := by
    calc
      _ ≤ ((4*(m+1)*L)*w)/w := Nat.div_le_div_right upper
      _ = _ := Nat.mul_div_cancel _ wp
  unfold small_box_cost
  change 2^(2^m)*(4*(2*cutoff m n/w+1)^m) ≤ _
  have h := Nat.mul_le_mul_left (2^(2^m)) (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right d 1) m))
  exact h.trans_eq (by ring)
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.cutoff
#print axioms Green53AlignedGaussianWindows.cutoff_large
#print axioms Green53AlignedGaussianWindows.central_cost_bound
#print axioms Green53AlignedGaussianWindows.scaled_cost_bound
