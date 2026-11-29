import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Uniform denominators for the free part of a block at a prescribed set of points. -/
namespace Erdos722.PrescribedPacking

def packingFactor (k : ℕ) := 4^k*k.factorial

theorem free_denominator {v m k b : ℕ} (room : 2*m≤v) (large : 4*k≤v) (small : b≤k) :
    v^b ≤ packingFactor k*(v-m).choose b := by
  have base : v≤4*(v-m+1-b) := by omega
  calc
    _ ≤ (4*(v-m+1-b))^b := Nat.pow_le_pow_left base _
    _ = 4^b*(v-m+1-b)^b := mul_pow ..
    _ ≤ 4^b*(v-m).descFactorial b := Nat.mul_le_mul_left _ ((v-m).pow_sub_le_descFactorial _)
    _ = (4^b*b.factorial)*(v-m).choose b := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) small)
      (Nat.factorial_le small))

theorem low_power_cost {v t k a x C : ℕ} (vp : 0<v) (rank : a≤t) (large : 2*t<k)
    (bound : v^(k-a)*x ≤ C*(v^a*v^(t-a)*v^(t-a))) : v*x≤C := by
  have e : a+(t-a)+(t-a) = 2*t-a := by omega
  have poweq : v^a*v^(t-a)*v^(t-a)=v^(2*t-a) := by rw [←pow_add,←pow_add,e]
  rw [poweq] at bound
  apply Nat.le_of_mul_le_mul_left _ (show 0<v^(2*t-a) from Nat.pow_pos vp)
  calc
    _ = v^((2*t-a)+1)*x := by rw [pow_succ]; ac_rfl
    _ ≤ v^(k-a)*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right vp (by omega))
    _ ≤ _ := bound.trans_eq (Nat.mul_comm ..)

#print axioms packingFactor
#print axioms free_denominator
#print axioms low_power_cost
end Erdos722.PrescribedPacking
