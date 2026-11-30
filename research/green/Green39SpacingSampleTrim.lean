import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Removing a neighbouring mark before taking binomial moments -/

open Finset
open scoped Classical

namespace Green39SpacingSampleTrim

variable {I Ω : Type*} [DecidableEq I]

def trim (next : I → I) (raw : Finset I) : Finset I :=
  raw.filter fun i => next i∉raw

theorem separated (next : I → I) (raw : Finset I) {i : I} (inside : i∈trim next raw) :
    next i∉trim next raw := fun h => (mem_filter.mp inside).2 (mem_filter.mp h).1

theorem empty_error (next : I → I) (raw : Finset I) (empty : trim next raw=∅) (hit : raw.Nonempty) :
    ∃ i∈raw, next i∈raw := by
  obtain ⟨i,hi⟩ := hit
  refine ⟨i,hi,?_⟩
  by_contra no
  have yes : i∈trim next raw := mem_filter.mpr ⟨hi,no⟩
  simp [empty] at yes

/-- For any tuple of prescribed keys, trimming can lose a sample only if some key
has an occupied successor in addition to all the prescribed ones. -/
theorem joint_loss (next : I → I) (W : Finset Ω) (raw : Ω → Finset I) (S : Finset I) :
    (W.filter (fun x => S⊆raw x)).card ≤
      (W.filter (fun x => S⊆trim next (raw x))).card +
        ∑ i∈S, (W.filter (fun x => S⊆raw x ∧ next i∈raw x)).card := by
  classical
  let M := W.filter (fun x => S⊆raw x)
  let T := W.filter (fun x => S⊆trim next (raw x))
  let extra := fun i => W.filter (fun x => S⊆raw x ∧ next i∈raw x)
  have sub : M ⊆ T ∪ S.biUnion extra := by
    intro x hx
    obtain ⟨inW,present⟩ := mem_filter.mp hx
    by_cases ok : S⊆trim next (raw x)
    · exact mem_union_left _ (mem_filter.mpr ⟨inW,ok⟩)
    · obtain ⟨i,hi,missing⟩ := not_subset.mp ok
      have bad : next i∈raw x := by
        by_contra no
        exact missing (mem_filter.mpr ⟨present hi,no⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨inW,present,bad⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

/-- Summing over prescribed key sets gives the ordinary binomial moment of the mark count. -/
theorem binomial_moment [Fintype I] (W : Finset Ω) (raw : Ω → Finset I) (j : ℕ) :
    (∑ x∈W, (raw x).card.choose j) =
      ∑ S∈(univ : Finset I).powersetCard j,(W.filter (fun x => S⊆raw x)).card := by
  classical
  let keys := (univ : Finset I).powersetCard j
  let member := fun (x : Ω) (S : Finset I) => S⊆raw x
  have part (x : Ω) : keys.filter (fun S => S⊆raw x)=(raw x).powersetCard j := by
    ext S
    simp [keys,mem_powersetCard,and_comm]
  calc
    _ = ∑ x∈W, ∑ S∈keys, if member x S then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      dsimp only [member]
      simp only [sum_boole,part,card_powersetCard,Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      exact sum_boole _ _

#print axioms separated
#print axioms empty_error
#print axioms joint_loss
#print axioms binomial_moment

end Green39SpacingSampleTrim
