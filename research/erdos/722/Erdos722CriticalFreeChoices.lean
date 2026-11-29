import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! A uniform lower bound for the proportion of k-subsets left after prescribing m points. -/
namespace Erdos722.CriticalPrescriptions

private theorem choose_loss_step (n m a v : ℕ) (room : n + m ≤ v) :
    (n + m).choose (a+1) ≤ n.choose (a+1) + m*(v-1).choose a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (by omega)
    have tail := Nat.choose_le_choose a (by omega : n + m ≤ v - 1)
    calc
      _ = (n+m).choose a + (n+m).choose (a+1) := Nat.choose_succ_succ _ _
      _ ≤ (v-1).choose a + (n.choose (a+1) + m*(v-1).choose a) := Nat.add_le_add tail prev
      _ = _ := by rw [Nat.succ_mul]; ring

theorem choose_after_prescription {v m k : ℕ} (fits : m ≤ v) (pos : 0 < k) :
    v*(v.choose k) ≤ v*((v-m).choose k) + m*k*(v.choose k) := by
  by_cases zero : v = 0
  · subst v
    simp
  have lost := choose_loss_step (v-m) m (k-1) v (by omega)
  rw [Nat.sub_add_cancel fits,show k-1+1 = k by omega] at lost
  have eq := Nat.add_one_mul_choose_eq (v-1) (k-1)
  rw [show v-1+1=v by omega,show k-1+1=k by omega] at eq
  calc
    _ ≤ v*((v-m).choose k + m*(v-1).choose (k-1)) := Nat.mul_le_mul_left v lost
    _ = v*((v-m).choose k) + m*(v*((v-1).choose (k-1))) := by ring
    _ = _ := by rw [eq];ring

theorem free_choose_fraction {v m k : ℕ} (vp : 0 < v) (kp : 0 < k)
    (room : 8*m*k ≤ v) : 7*v.choose k ≤ 8*(v-m).choose k := by
  have fit : m ≤ v := (Nat.le_mul_of_pos_right m kp).trans (by nlinarith only [room])
  have lost := choose_after_prescription fit kp
  have upper := Nat.mul_le_mul_right (v.choose k) room
  apply Nat.le_of_mul_le_mul_left _ vp
  nlinarith only [lost,upper]

#print axioms choose_after_prescription
#print axioms free_choose_fraction
end Erdos722.CriticalPrescriptions
