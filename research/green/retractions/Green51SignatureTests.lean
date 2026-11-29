import Green51SignaturePacking
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Tauto

/-! # The three linear tests on the signature space -/

namespace Green51SignaturePacking

open Finset
open scoped Classical

def test : Fin 3 → K →ₗ[ZMod 2] ZMod 2 :=
  ![LinearMap.snd _ _ _, LinearMap.fst _ _ _, LinearMap.fst _ _ _ + LinearMap.snd _ _ _]

/-- Every pair of nonzero signatures is the one-set of one linear test. -/
theorem tests (s t : Fin 3) (ne : s ≠ t) :
    ∃ u : Fin 3, ∀ v : K, test u v = 1 ↔ v = tag s ∨ v = tag t := by
  have h : ∀ s t : Fin 3, s ≠ t →
      ∃ u : Fin 3, ∀ v : K, test u v = 1 ↔ v = tag s ∨ v = tag t := by decide
  exact h s t ne

/-- The size of a union of two signature classes counts its two parts. -/
theorem pair_card {ι : Type*} (S : Finset ι) (sig : ι → K) (s t u : Fin 3) (ne : s ≠ t)
    (ht : ∀ v, test u v = 1 ↔ v = tag s ∨ v = tag t) :
    (S.filter (fun x => sig x = tag s)).card + (S.filter (fun x => sig x = tag t)).card =
      (S.filter (fun x => test u (sig x) = 1)).card := by
  classical
  have inj : Function.Injective tag := by decide
  have E : S.filter (fun x => test u (sig x) = 1) =
      (S.filter (fun x => sig x = tag s)) ∪ (S.filter (fun x => sig x = tag t)) := by
    ext x
    simp only [mem_filter,mem_union,ht]
    tauto
  rw [E,card_union_of_disjoint]
  rw [disjoint_left]
  intro x h1 h2
  exact ne (inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))

/-- Restriction to a finite subtype preserves the number of hits. -/
theorem subtype_hits {ι : Type*} (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (univ.filter (fun i : S => p i)).card = (S.filter p).card := by
  classical
  let v : S ↪ ι := Function.Embedding.subtype _
  have eq : (univ.filter (fun i : S => p i)).map v = S.filter p := by
    ext j
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hj,hp⟩
      exact ⟨⟨j,hj⟩,hp,rfl⟩
  rw [←eq,card_map]

end Green51SignaturePacking

#print axioms Green51SignaturePacking.test
#print axioms Green51SignaturePacking.tests
#print axioms Green51SignaturePacking.pair_card
#print axioms Green51SignaturePacking.subtype_hits
