import Green51NonsumsetHyperplanes

/-! # Two-term count with an explicit remainder -/

open scoped Pointwise

namespace Green51HyperplaneRoots
open Finset Green51DirectionCounts Green51EventCounts
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

/-- Two inclusion-exclusion terms with a uniform bound for the remainder. -/
theorem fixed_hyperplane (q : ℕ) (sz : Fintype.card G = 8*q) :
    (8*q-1) * 3^(4*q) ≤ (fixedFamily G).card + 1 + (8*q-1).choose 2 * 7^(2*q) ∧
    (fixedFamily G).card + 1 + (8*q-1).choose 2 * 7^(2*q) ≤
      (8*q-1) * 3^(4*q) + (8*q-1).choose 3 * 35^q := by
  classical
  have pos : 0 < Fintype.card G := Fintype.card_pos
  have large : 1 < Fintype.card G := by omega
  have n : (dirs G).card = 8*q-1 := by simp [dirs, card_erase_of_mem, sz]
  have h := short_bonferroni (dirs G) univ (fun u (B : Finset G) => u ∉ B+B)
  change moment G 1 ≤ _ + moment G 2 ∧ _ + moment G 2 ≤ moment G 1 + moment G 3 at h
  rw [nonsumset_event large, first q sz, second q sz, n] at h
  exact ⟨h.1, h.2.trans (Nat.add_le_add_left (by simpa only [n] using third q sz) _)⟩

end Green51HyperplaneRoots

#print axioms Green51HyperplaneRoots.fixed_hyperplane
