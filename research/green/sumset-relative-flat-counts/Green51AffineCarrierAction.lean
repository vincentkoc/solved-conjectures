import Green51DistinctQuotientFlats
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # Affine automorphisms act on the distinct flat carriers -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Module
open scoped Classical

abbrev Motion (d : ℕ) := Cube d ≃ᵃ[ZMod 2] Cube d
abbrev Carrier (d r : ℕ) := ↥(flatFamily d r)

noncomputable instance motionFintype (d : ℕ) : Fintype (Motion d) :=
  Fintype.ofInjective (fun g : Motion d => (g : Cube d → Cube d)) DFunLike.coe_injective

noncomputable def moved {d : ℕ} (g : Motion d) (s : Finset (Cube d)) := s.map g.toEquiv.toEmbedding

theorem translated_carrier {d r : ℕ} {s : Finset (Cube d)} (hs : s∈flatFamily d r) (g : Motion d) :
    moved g s∈flatFamily d r := by
  obtain ⟨W,nonempty,rank,ident⟩ := (geometric_iff s).mp hs
  apply (geometric_iff _).mpr
  refine ⟨W.map g.toAffineMap,?_,?_,?_⟩
  · exact nonempty.image g
  · rw [AffineSubspace.map_direction]
    exact (g.linear.submoduleMap W.direction).finrank_eq ▸ rank
  · rw [AffineSubspace.coe_map,←ident]
    exact Finset.coe_map ..

noncomputable instance carrierAction (d r : ℕ) : MulAction (Motion d) (Carrier d r) where
  smul g s := ⟨moved g s.1,translated_carrier s.2 g⟩
  one_smul s := by
    apply Subtype.ext
    change moved (1 : Motion d) s.1=s.1
    ext x
    simp [moved]
    rfl
  mul_smul g h s := by
    apply Subtype.ext
    change moved (g*h) s.1=moved g (moved h s.1)
    simp only [moved,Finset.map_map]
    rfl

theorem carrier_smul {d r : ℕ} (g : Motion d) (s : Carrier d r) :
    ((g • s : Carrier d r) : Finset (Cube d))=moved g s.1 := rfl

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.translated_carrier
#print axioms Green51AffineCountConcentration.carrier_smul
