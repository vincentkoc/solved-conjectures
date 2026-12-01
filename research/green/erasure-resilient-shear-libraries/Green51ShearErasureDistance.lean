import Green51PreselectedShearDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Minimum distance after erasing selected shears -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51ShearErasureCodes

variable {V : Type*} [AddCommGroup V] [Module F V] {t : ℕ}

theorem spanning_iff (B : Fin t → V) :
    Submodule.span F (Set.range B)=⊤ ↔ ∀ φ : Module.Dual F V,φ≠0 → ∃ j,φ (B j)≠0 := by
  classical
  constructor
  · intro top φ non
    by_contra! h
    have le : Submodule.span F (Set.range B)≤LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h j
    rw [top,top_le_iff,LinearMap.ker_eq_top] at le
    exact non le
  · intro test
    rw [←Submodule.dualAnnihilator_eq_bot_iff,eq_bot_iff]
    intro φ hφ
    by_contra hn
    have non : φ≠0 := by simpa only [Submodule.mem_bot] using hn
    obtain ⟨j,hj⟩ := test φ non
    exact hj ((Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span ⟨j,rfl⟩))

noncomputable def support (B : Fin t → V) (φ : Module.Dual F V) : Finset (Fin t) :=
  univ.filter fun j => φ (B j)≠0

def erase (B : Fin t → V) (D : Finset (Fin t)) (j : Fin t) : V := if j∈D then 0 else B j

theorem survives_iff (B : Fin t → V) (d : ℕ) :
    (∀ D : Finset (Fin t),D.card≤d → Submodule.span F (Set.range (erase B D))=⊤) ↔
      ∀ φ : Module.Dual F V,φ≠0 → d<(support B φ).card := by
  classical
  constructor
  · intro good φ non
    by_contra! h
    obtain ⟨j,hj⟩ := (spanning_iff _).mp (good _ h) φ non
    by_cases mem : j∈support B φ
    · simpa [erase,mem] using hj
    · have zero : φ (B j)=0 := by simpa [support] using mem
      simpa [erase,mem,zero] using hj
  · intro dist D small
    apply (spanning_iff _).mpr
    intro φ non
    have nsub : ¬ support B φ ⊆ D := fun incl => (Nat.not_lt_of_ge ((card_le_card incl).trans small)) (dist φ non)
    obtain ⟨j,mem,out⟩ := not_subset.mp nsub
    have hit : φ (B j)≠0 := (mem_filter.mp mem).2
    exact ⟨j,by simpa [erase,out] using hit⟩

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.spanning_iff
#print axioms Green51ShearErasureCodes.support
#print axioms Green51ShearErasureCodes.erase
#print axioms Green51ShearErasureCodes.survives_iff
