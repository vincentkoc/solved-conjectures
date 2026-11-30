import Erdos478BoundedCountObservables
import Erdos478PoissonCollisionAtoms

/-! A uniform total-variation estimate on each coset containing the alternating action. -/

namespace Erdos478.JointPoisson
open scoped Classical
open Finset Equiv MulAction FrobeniusCounts PoissonGaps

theorem alternating_test {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (N : Subgroup G) [Fintype N] (alt : alternatingGroup Y ≤ N.map (toPermHom G Y))
    (g : G) (r : ℕ) (room : r+3≤Fintype.card Y) (f : ℕ → ℝ) (hf : ∀ b, 0≤f b ∧ f b≤1) :
    |uniform N (fun u ↦ f (fixedCount Y (u.val*g)))-step f| ≤ cost r := by
  let Z (u : N) := fixedCount Y (u.val*g)
  apply test_error f hf (atom Z)
  · intro b hb
    have he := coset_atom_error N alt g b ((r-b)/2) (by omega)
    exact he.trans (atom_budget (n:=r) (by omega))
  · apply finite_test_cut Z f hf
    exact alternating_coset_choose N r (by omega) alt g

/-- The approximation applies to every subset of the possible fixed-point
counts, with a single error bound independent of that subset and the coset. -/
theorem alternating_event {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (N : Subgroup G) [Fintype N] (alt : alternatingGroup Y ≤ N.map (toPermHom G Y))
    (g : G) (r : ℕ) (room : r+3≤Fintype.card Y) (S : Set ℕ) :
    |uniform N (fun u ↦ if fixedCount Y (u.val*g)∈S then 1 else 0)-
      step (fun b ↦ if b∈S then 1 else 0)| ≤ cost r := by
  classical
  exact alternating_test N alt g r room (fun b ↦ if b∈S then (1:ℝ) else 0)
    (fun _ ↦ by split_ifs <;> norm_num)

#print axioms alternating_test
#print axioms alternating_event
end Erdos478.JointPoisson
