import Green51PolarSubsetWeights
import Mathlib.Data.Fintype.EquivFin

/-! # The surviving assignments in a full order binary difference -/


open Finset Fintype
open scoped Classical

namespace Green51ReducedTrace

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

theorem used_full_iff (f : J → Option I) :
    used f = univ ↔ ∀ i,∃ j,f j = some i := by
  classical
  simp [used,Finset.eq_univ_iff_forall]

theorem smaller_misses (f : J → Option I) (lt : Fintype.card J < Fintype.card I) : used f ≠ univ := by
  intro eq
  choose g val using (used_full_iff f).mp eq
  have inj : Function.Injective g := fun i j h => Option.some.inj ((val i).symm.trans ((congrArg f h).trans (val j)))
  exact (not_le_of_gt lt) (card_le_of_injective g inj)

theorem used_bijection (f : J → Option I) (eq : Fintype.card J = Fintype.card I) :
    used f = univ ↔ ∃ e : J ≃ I, f = fun j => some (e j) := by
  constructor
  · intro full
    choose g val using (used_full_iff f).mp full
    have inj : Function.Injective g := fun i j h => Option.some.inj ((val i).symm.trans ((congrArg f h).trans (val j)))
    let e := Equiv.ofBijective g ((bijective_iff_injective_and_card g).mpr ⟨inj,eq.symm⟩)
    refine ⟨e.symm,funext (fun j => ?_)⟩
    have good := val (e.symm j)
    change f (e (e.symm j)) = _ at good
    simpa using good
  · rintro ⟨e,rfl⟩
    exact (used_full_iff _).mpr (fun i => ⟨e.symm i,by simp⟩)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.used_full_iff
#print axioms Green51ReducedTrace.smaller_misses
#print axioms Green51ReducedTrace.used_bijection
