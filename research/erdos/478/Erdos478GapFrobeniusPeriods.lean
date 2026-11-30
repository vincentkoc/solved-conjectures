import Erdos478TernaryGapSplitting
import Mathlib.Dynamics.PeriodicPts.Defs

/-! A nonfixed residue point in an orbit of period coprime to the gap
length obstructs a Frobenius lift of that length. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Function
noncomputable section

theorem power_period_obstruction {R : Type*} [Monoid R] {q d k : ℕ} {x : R}
    (cop : d.Coprime k) (orbit : IsPeriodicPt (fun y : R => y ^ q) d x)
    (moves : x ^ q ≠ x) : ¬ IsPeriodicPt (fun y : R => y ^ q) k x := by
  intro also
  have short := orbit.gcd also
  rw [cop.gcd_eq_one] at short
  exact moves (by simpa [IsPeriodicPt, IsFixedPt] using short)

def residueObstruction (q k : ℕ) : Prop :=
  ∀ (R : Type) [Field R] [CharP R q], (descPochhammer R k - 1).Splits →
    ∃ x : R, ¬ IsPeriodicPt (fun y : R => y ^ q) k x

theorem ternary_residue_obstruction {k : ℕ} (chosen : ternaryClass k) :
    residueObstruction 3 k := by
  intro R _ _ split
  obtain ⟨x, hx⟩ := ternary_gap_splitting_square chosen split
  have cubed : x ^ 3 = -x := by rw [pow_succ, hx, neg_one_mul]
  have period : IsPeriodicPt (fun y : R => y ^ 3) 2 x := by
    change (x ^ 3) ^ 3 = x
    calc
      _ = (-x) ^ 3 := by rw [cubed]
      _ = -(x ^ 3) := by ring
      _ = x := by rw [cubed, neg_neg]
  have moves : x ^ 3 ≠ x := by
    intro fixed
    have eq := ternary_core_at_i hx
    rw [fixed, sub_self] at eq
    simp [← eq] at hx
  have odd : Odd k := by unfold ternaryClass at chosen; exact Nat.odd_iff.mpr (by omega)
  exact ⟨x, power_period_obstruction odd.coprime_two_left period moves⟩

#print axioms power_period_obstruction
#print axioms residueObstruction
#print axioms ternary_residue_obstruction
end
end Erdos478.PrimeLengthSieve
