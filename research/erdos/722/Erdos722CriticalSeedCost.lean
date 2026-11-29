import Erdos722CriticalSeededSpectrum

/-! A single degree-t budget in the prescribed points and the requested new intersections. -/
namespace Erdos722.CriticalPrescriptions
open PrescribedPacking

def seedFactor (t : ℕ) :=
  let k := 2*t
  16*t^2 + blockFactor t k*(k+k*k^t) + 8*k*k + 4*packingFactor k*((t-1)*k+k^t)

theorem seed_cost {v t u j : ℕ} (tp : 0 < t) (budget : seedFactor t*(u+j+1)^t < v) :
    let k := 2*t
    let m := u+k*j
    16*t^2 ≤ v ∧ blockFactor t k*(m+k*m.choose t) < v ∧
      8*m*k ≤ v ∧ 4*packingFactor k*((t-1)*m+m.choose t) < v := by
  let k := 2*t
  let m := u+k*j
  let z := (u+j+1)^t
  have kp : 1 ≤ k := by dsimp [k]; omega
  have one : 1 ≤ z := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have um : m ≤ k*(u+j+1) := by
    have small := Nat.le_mul_of_pos_left u kp
    dsimp [m]
    nlinarith only [small,kp]
  have mz := um.trans (Nat.mul_le_mul_left k (Nat.le_self_pow tp.ne' (u+j+1)))
  have c : m.choose t ≤ k^t*z := (Nat.choose_le_pow ..).trans
    ((Nat.pow_le_pow_left um _).trans_eq (mul_pow ..))
  have a : 16*t^2 ≤ (16*t^2)*z := by simpa using Nat.mul_le_mul_left (16*t^2) one
  have b : blockFactor t k*(m+k*m.choose t) ≤ (blockFactor t k*(k+k*k^t))*z :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add mz (Nat.mul_le_mul_left k c))).trans_eq (by ring)
  have r : 8*m*k ≤ (8*k*k)*z := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 8 mz)).trans_eq (by ring)
  have s : 4*packingFactor k*((t-1)*m+m.choose t) ≤ (4*packingFactor k*((t-1)*k+k^t))*z :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left (t-1) mz) c)).trans_eq (by ring)
  change (16*t^2+blockFactor t k*(k+k*k^t)+8*k*k+4*packingFactor k*((t-1)*k+k^t))*z < v at budget
  simp only [Nat.add_mul] at budget
  change 16*t^2 ≤ v ∧ blockFactor t k*(m+k*m.choose t) < v ∧ 8*m*k ≤ v ∧ 4*packingFactor k*((t-1)*m+m.choose t) < v
  omega

#print axioms seedFactor
#print axioms seed_cost
end Erdos722.CriticalPrescriptions
