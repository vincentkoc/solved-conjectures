import Green51SquarePolynomialRecurrence
import Mathlib.Data.Real.Basic

/-! # Second-direction survival decreases with the row size -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionProfiles Finset
open scoped Polynomial

def base (r k : ℕ) : ℕ := (2*r).choose k * 2^k
noncomputable def share (r k : ℕ) : ℝ := ((squareP^r).coeff k : ℝ) / base r k

theorem base_step (r k : ℕ) :
    base r (k+1) * (k+1)=2*(2*r-k)*base r k := by
  unfold base
  rw [pow_succ]
  have h := Nat.choose_succ_right_eq (2*r) k
  calc
    _ = ((2*r).choose (k+1)*(k+1))*(2^k*2) := by ring
    _ = _ := by rw [h]; ring

theorem base_pos (r k : ℕ) (le : k≤2*r) : 0<base r k :=
  Nat.mul_pos (Nat.choose_pos le) (by positivity)

theorem share_step (r k : ℕ) (hk : k<2*r) : share r (k+1) ≤ share r k := by
  have a := next_coefficient r k hk.le
  have b := base_step r k
  have cross : (squareP^r).coeff (k+1) * base r k ≤ (squareP^r).coeff k * base r (k+1) := by
    suffices t : ((squareP^r).coeff (k+1) * base r k)*(k+1) ≤
        ((squareP^r).coeff k * base r (k+1))*(k+1) by
      exact Nat.le_of_mul_le_mul_right t (by omega)
    calc
      _ = ((squareP^r).coeff (k+1)*(k+1))*base r k := by ring
      _ ≤ (2*(2*r-k)*(squareP^r).coeff k)*base r k := Nat.mul_le_mul_right _ a
      _ = (squareP^r).coeff k*(base r (k+1)*(k+1)) := by rw [b]; ring
      _ = _ := by ring
  have pos : 0<(base r k:ℝ) := by exact_mod_cast base_pos r k hk.le
  have next : 0<(base r (k+1):ℝ) := by exact_mod_cast base_pos r (k+1) hk
  exact (div_le_div_iff₀ next pos).mpr (by exact_mod_cast cross)

theorem share_antitone (r : ℕ) {j k : ℕ} (jk : j≤k) (bound : k≤2*r) : share r k≤share r j := by
  induction k, jk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact (share_step r k (by omega)).trans (ih (by omega))

end Green51SliceThreshold

#print axioms Green51SliceThreshold.base
#print axioms Green51SliceThreshold.share
#print axioms Green51SliceThreshold.base_step
#print axioms Green51SliceThreshold.base_pos
#print axioms Green51SliceThreshold.share_step
#print axioms Green51SliceThreshold.share_antitone
