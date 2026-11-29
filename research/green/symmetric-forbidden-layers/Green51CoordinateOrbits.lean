import Green51RadialCubeFamilies

/-! # Coordinate permutations characterize the full Hamming layers -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green50Downsets Green50Sharp
open scoped Classical

def PermutationInvariant {n : ℕ} (A : Finset (Cube n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Cube n), (x ∘ σ ∈ A ↔ x ∈ A)

theorem reindex_weight {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Cube n) :
    (supp (x ∘ σ)).card = (supp x).card := by
  have h : supp (x ∘ σ) = (supp x).map σ.symm.toEmbedding := by
    ext j
    simp [supp,mem_map_equiv]
  rw [h,card_map]

theorem permute_of_weight {n : ℕ} {x y : Cube n} (eq : (supp x).card = (supp y).card) :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  let e : ↥(supp y) ≃ ↥(supp x) := Fintype.equivOfCardEq (by simpa using eq.symm)
  refine ⟨e.extendSubtype,?_⟩
  funext i
  change x (e.extendSubtype i) = y i
  have bit : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  by_cases h : i ∈ supp y
  · have k := e.extendSubtype_mem i h
    have p := (mem_filter.mp h).2
    have q := (mem_filter.mp k).2
    exact ((bit _).resolve_left q).trans ((bit _).resolve_left p).symm
  · have k := e.extendSubtype_not_mem i h
    have p : y i = 0 := by simpa [supp] using h
    have q : x (e.extendSubtype i) = 0 := by simpa [supp] using k
    exact q.trans p.symm

theorem invariant_iff {n : ℕ} (A : Finset (Cube n)) : PermutationInvariant A ↔ Radial A := by
  constructor
  · intro h x y eq
    obtain ⟨σ,rfl⟩ := permute_of_weight eq
    exact (h σ x).symm
  · intro h σ x
    exact h _ _ (reindex_weight σ x)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.PermutationInvariant
#print axioms Green51SymmetricLayers.reindex_weight
#print axioms Green51SymmetricLayers.permute_of_weight
#print axioms Green51SymmetricLayers.invariant_iff
