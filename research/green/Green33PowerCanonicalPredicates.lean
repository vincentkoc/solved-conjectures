import Green33PowerCountingBounds
import Green33TailEnergy

/-! # Comparison with Green's cyclic basis and ordered representation counts -/

namespace Green33PowerCanonicalPredicates

open Finset Green33MultiplicityGraphLift Green33PowerPatch
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem sum_count (S : Finset G) (h : G) :
    (pairs false S S h).card = Green33Multiplicity.reps S h := rfl

theorem difference_count (S : Finset G) (h : G) :
    (pairs true S S h).card = Green33TailEnergy.diffReps S h := by
  simp [pairs,sign,Green33TailEnergy.diffReps,sub_eq_add_neg]

/-- At multiplicity one the positive sign recovers the covering condition
in the pinned Green 33 declaration verbatim on each cyclic group. -/
theorem one_sum_basis_iff (S : Finset G) : Basis false 1 S ↔ S+S=univ := by
  constructor
  · intro hs
    apply eq_univ_of_forall
    intro h
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (hs h)
    obtain ⟨ha,hb,he⟩ := mem_pairs.mp hab
    exact mem_add.mpr ⟨a,ha,b,hb,he⟩
  · intro hs h
    have hh : h ∈ S+S := hs ▸ mem_univ h
    obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hh
    exact card_pos.mpr ⟨(a,b),mem_pairs.mpr ⟨ha,hb,he⟩⟩

#print axioms Green33PowerCanonicalPredicates.sum_count
#print axioms Green33PowerCanonicalPredicates.difference_count
#print axioms Green33PowerCanonicalPredicates.one_sum_basis_iff

end Green33PowerCanonicalPredicates
