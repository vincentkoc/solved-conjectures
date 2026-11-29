import Green51FlatDeletionMatching

/-! # Missing flat points after deleting labels -/

open Finset Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

noncomputable def missing (C : Finset G) (W : Submodule F G) (t : G) : Finset W :=
  univ.filter fun w : W => t+w.val∉C+C

theorem deletion_bound {A C : Finset G} (ca : C⊆A) (noLinear : ¬FlatAt A 0)
    (W : Submodule F G) (t : G) (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A))
    (high : 3≤Module.finrank F W) : (missing C W t).card ≤ (A\C).card := by
  classical
  obtain ⟨e,ea,_,survives⟩ := matching noLinear W t inside high
  let pick (w : W) := (w,decide (e (w,false)∈C))
  have outside {w : W} (h : w∈missing C W t) : e (pick w)∉C := by
    have miss := (mem_filter.mp h).2
    by_cases f : e (w,false)∈C
    · have o : e (w,true)∉C := fun ht => miss ((survives C ca w).mpr ⟨f,ht⟩)
      simpa [pick,f] using o
    · simpa [pick,f] using f
  apply card_le_card_of_injOn (fun w => e (pick w))
  · intro w hw
    exact mem_sdiff.mpr ⟨ea _,outside hw⟩
  · intro u _ v _ eq
    exact congrArg Prod.fst (e.injective eq)

end Green51FlatDeletions
#print axioms Green51FlatDeletions.deletion_bound
