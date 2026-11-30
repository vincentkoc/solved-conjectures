import Green39TouchingGapTests
import Mathlib.Data.Sum.Basic
import Mathlib.Tactic.FinCases

/-! # Disjoint spacing coordinates for separated sets of cyclic keys -/

open Finset Green39TouchingGapTests
open scoped Classical

namespace Green39SpacingEdgeCoordinates

variable {I : Type*} [DecidableEq I]

def separate (σ : I ≃ I) (S : Finset I) := ∀ i∈S, σ i∉S

def distant (σ : I ≃ I) (S : Finset I) := separate σ S ∧ ∀ i∈S, σ (σ i)∉S

/-- Two coordinates per key, shared by no other key of the set. -/
def pair (σ : I ≃ I) (S : Finset I) (sep : separate σ S) : (S ⊕ S) ↪ I where
  toFun := Sum.elim Subtype.val (fun x => σ x.1)
  inj' := Sum.elim_injective.mpr ⟨Subtype.val_injective, σ.injective.comp Subtype.val_injective,
    fun a b eq => sep b.1 b.2 (eq ▸ a.2)⟩

def three (σ : I ≃ I) (i : I) : Fin 3 → I := ![i, σ i, σ (σ i)]

/-- To add the right neighbour of a key, expose three consecutive gap sites and two
further sites per remaining key. Separation by two steps makes this an embedding. -/
def touching (σ : I ≃ I) (S : Finset I) (apart : distant σ S) (i : I) (hi : i∈S) :
    Layout (S.erase i) ↪ I := by
  let U := S.erase i
  have inS {x : I} (hx : x∈U) := (mem_erase.mp hx).2
  have ne {x : I} (hx : x∈U) := (mem_erase.mp hx).1
  have sep : separate σ U := fun x hx hit => apart.1 x (inS hx) (inS hit)
  have no₁ : i≠σ i := fun h => apart.1 i hi (h ▸ hi)
  have no₂ : i≠σ (σ i) := fun h => apart.2 i hi (h ▸ hi)
  have no₃ : σ i≠σ (σ i) := fun h => no₁ (σ.injective h)
  refine ⟨Sum.elim (three σ i) (pair σ U sep),Sum.elim_injective.mpr ⟨?_,(pair σ U sep).injective,?_⟩⟩
  · intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all [three]
  · intro a b
    cases b with
    | inl u =>
      fin_cases a
      · exact (ne u.2).symm
      · change σ i ≠ u.1
        exact fun h => apart.1 i hi (h.symm ▸ inS u.2)
      · change σ (σ i) ≠ u.1
        exact fun h => apart.2 i hi (h.symm ▸ inS u.2)
    | inr u =>
      fin_cases a
      · exact fun h => apart.1 u.1 (inS u.2) (h ▸ hi)
      · exact fun h => (ne u.2) (σ.injective h.symm)
      · exact fun h => apart.1 i hi ((σ.injective h).symm ▸ inS u.2)

#print axioms pair
#print axioms touching

end Green39SpacingEdgeCoordinates
