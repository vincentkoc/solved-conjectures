import Erdos722AlignedInducedMatching

/-! One polynomial cutoff suffices for every prescribed intersection up to its endpoint. -/
namespace Erdos722.PrescribedPacking

def intervalFactor (t k : ℕ) :=
  2*k + blockFactor t k*(k+k*k^t) + packingFactor k*(t+k^t)

theorem interval_cost {t k j v : ℕ} (tp : 0<t) (budget : intervalFactor t k*(j+1)^t<v) :
    2*(k*j)≤v ∧ placementCost t k j<v ∧ packingFactor k*(t+(k*j).choose t)<v := by
  let z := (j+1)^t
  have one : 1≤z := Nat.one_le_pow _ _ (Nat.succ_pos j)
  have jz : j≤z := (Nat.le_succ j).trans (Nat.le_self_pow tp.ne' _)
  have m := Nat.mul_le_mul_left k jz
  have c : (k*j).choose t≤k^t*z := (Nat.choose_le_pow ..).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ j) t))
  have l₁ : 2*(k*j)≤(2*k)*z := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 m
  have l₂ : placementCost t k j≤(blockFactor t k*(k+k*k^t))*z := by
    apply (Nat.mul_le_mul_left (blockFactor t k) (Nat.add_le_add m (Nat.mul_le_mul_left k c))).trans_eq
    ring
  have l₃ : packingFactor k*(t+(k*j).choose t)≤(packingFactor k*(t+k^t))*z := by
    have tcz := Nat.add_le_add (show t≤t*z by simpa using Nat.mul_le_mul_left t one) c
    apply (Nat.mul_le_mul_left (packingFactor k) tcz).trans_eq
    ring
  change (2*k+blockFactor t k*(k+k*k^t)+packingFactor k*(t+k^t))*z<v at budget
  rw [Nat.add_mul,Nat.add_mul] at budget
  omega

#print axioms intervalFactor
#print axioms interval_cost
end Erdos722.PrescribedPacking
