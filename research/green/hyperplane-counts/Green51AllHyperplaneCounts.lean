import Green51HyperplaneTransvection
import Green51FixedHyperplaneCount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The exact correction for varying hyperplanes -/

open scoped Pointwise

namespace Green51HyperplaneForms
open Finset Green51HyperplaneRoots
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

noncomputable def allForms (G : Type*) [AddCommGroup G] [Module F G] [Fintype G] :
    Finset (G →ₗ[F] F) := by
  classical
  letI : Finite (G →ₗ[F] F) := Finite.of_injective (fun (l : G →ₗ[F] F) => (l : G → F)) DFunLike.coe_injective
  letI := Fintype.ofFinite (G →ₗ[F] F)
  exact univ.erase 0

theorem mem_all {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] (l : G →ₗ[F] F) :
    l ∈ allForms G ↔ l≠0 := by classical simp [allForms]

theorem count_forms (G : Type*) [AddCommGroup G] [Module F G] [Fintype G] :
    (allForms G).card = Fintype.card G-1 := by
  classical
  let : Finite (G →ₗ[F] F) := Finite.of_injective (fun (l : G →ₗ[F] F) => (l : G → F)) DFunLike.coe_injective
  let := Fintype.ofFinite (G →ₗ[F] F)
  let e := (Module.Basis.ofVectorSpace F G).toDualEquiv
  have size : Fintype.card (G →ₗ[F] F) = Fintype.card G := Fintype.card_congr e.symm.toEquiv
  simp [allForms,card_erase_of_mem,size]

theorem reference_family :
    bad (LinearMap.fst F F V) = fixedFamily V := by
  ext S
  simp only [bad,mem_filter,mem_univ,true_and,incident,bad_families]
  apply and_congr_left'
  constructor
  · intro sub v
    exact sub ((mem_plane ..).2 rfl)
  · rintro full ⟨b,v⟩ h
    have hb : b=0 := (mem_plane ..).1 h
    simpa [hb] using full v

theorem all_hyperplanes :
    (among (allForms (F × V))).card + (2*Fintype.card V-1).choose 2 =
      (2*Fintype.card V-1) * (fixedFamily V).card := by
  classical
  have pos : (LinearMap.fst F F V) ≠ 0 := by
    intro eq
    have h := DFunLike.congr_fun eq ((1 : F),(0 : V))
    exact one_ne_zero (show (1:F)=0 from h)
  have same (l) (mem : l ∈ allForms (F × V)) : (bad l).card=(fixedFamily V).card := by
    rw [←reference_family]
    exact homogeneous ((mem_all l).1 mem) pos
  have h := count_among _ (fun l hl => (mem_all l).1 hl) _ same
  rw [count_forms,Fintype.card_prod,show Fintype.card F=2 by decide] at h
  exact h

end Green51HyperplaneForms

#print axioms Green51HyperplaneForms.allForms
#print axioms Green51HyperplaneForms.mem_all
#print axioms Green51HyperplaneForms.count_forms
#print axioms Green51HyperplaneForms.reference_family
#print axioms Green51HyperplaneForms.all_hyperplanes
