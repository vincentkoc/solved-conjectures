import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Packing the three nonzero binary signatures -/

open Finset
namespace Green51SignaturePacking

abbrev K := ZMod 2 × ZMod 2

/-- The three nonzero pairs of parity bits. -/
def tag : Fin 3 → K := ![(1,0),(0,1),(1,1)]

/-- Match the shared supply first. Only the shortage of one signature can need
the other two signatures, and each of those has enough spare capacity. -/
theorem schedule (a b : Fin 3 → ℕ)
    (bound : ∀ s t, s ≠ t → a s + a t ≤ b s + b t) :
    ∃ split : Fin 3 → ℕ, (∀ s, split s ≤ a s) ∧
      ∀ t, (a t - split t) + (∑ s ∈ univ.erase t, split s) ≤ b t := by
  classical
  by_cases short : ∃ s, b s < a s
  · obtain ⟨s, hs⟩ := short
    let split (i : Fin 3) := if i = s then a s - b s else 0
    refine ⟨split, fun i => by by_cases eq : i = s <;> simp [split,eq], ?_⟩
    intro t
    have cross : (∑ i ∈ univ.erase t, split i) =
        if s = t then 0 else a s - b s := by
      simp [split, eq_comm]
    rw [cross]
    by_cases eq : t = s
    · subst t
      simp [split]
      omega
    · have := bound t s eq
      simp [eq,Ne.symm eq,split]
      omega
  · exact ⟨fun _ => 0, by simp, fun t => by simpa using (Nat.le_of_not_gt (fun h => short ⟨t,h⟩))⟩

end Green51SignaturePacking

#print axioms Green51SignaturePacking.K
#print axioms Green51SignaturePacking.tag
#print axioms Green51SignaturePacking.schedule
