import Green51SubdivisionTargets
import Green51SubdivisionCutCover
import Green51SubdivisionDensity

/-! # Spanning examples in ordinary binary coordinates -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary Green51ProjectiveWords Green51GirthFrame
open scoped Classical

theorem change_space {P Q T : Type*} [AddCommGroup P] [AddCommGroup Q] [Module F P] [Module F Q]
    (e:P ≃ₗ[F] Q) (v:T → P) (k:ℕ) :
    MapsTo (fun j => e (v j)) k ↔ MapsTo v k := by
  constructor
  · rintro ⟨f,hom⟩
    exact ⟨fun x => f (e x),fun x j => by simpa using hom (e x) j⟩
  · rintro ⟨f,hom⟩
    exact ⟨fun x => f (e.symm x),fun x j => by simpa using hom (e.symm x) j⟩

theorem move_circuit {P Q:Type*} [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q] [DecidableEq P] [DecidableEq Q]
    (e:P ≃ₗ[F] Q) {S B:Finset P} (h:ShortestOddCircuit S B) :
    ShortestOddCircuit (S.map e.toEquiv.toEmbedding) (B.map e.toEquiv.toEmbedding) := by
  classical
  refine ⟨map_subset_map.mpr h.1,by simpa using h.2.1,?_,?_⟩
  · rw [sum_map]
    change (∑ x∈B,e x)=0
    rw [←map_sum,h.2.2.1,map_zero]
  · intro R sub odd zero
    let T := R.map e.symm.toEquiv.toEmbedding
    have included : T ⊆ S := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp (sub hy)
      simpa using hz
    have z : (∑ v∈T,v)=0 := by
      rw [show T=_ from rfl,sum_map]
      change (∑ v∈R,e.symm v)=0
      rw [←map_sum,zero,map_zero]
    have b := h.2.2.2 T included (by simpa [T] using odd) z
    simpa [T] using b

theorem ordinary_examples (s:ℕ) :
    ∃ v:Slot J (2*s) ↪ (Fin (14*s+3) → F),
      Submodule.span F (Set.range v)=⊤ ∧ Fintype.card (Slot J (2*s))=7*(2*s+1) ∧
      (∃ C:Finset (Fin (14*s+3) → F), ShortestOddCircuit (univ.map v) C ∧ C.card=3*(2*s+1)) ∧
      ∀ k, MapsTo v k ↔ 3*(2*k+1) ≤ 7*(2*s+1) := by
  classical
  let E : G s ≃ₗ[F] (Fin (14*s+3) → F) := LinearEquiv.ofFinrankEq _ _ (by
    simp [G,Group,V,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,fano_counts.1];omega)
  let v := (edge s).trans E.toEquiv.toEmbedding
  have total : Submodule.span F (Set.range (edge s))=⊤ := by
    apply spans
    intro x
    by_cases h:x=0
    · exact Or.inl h
    · exact Or.inr ⟨⟨x,mem_erase.mpr ⟨h,mem_univ _⟩⟩,rfl⟩
  have ranges : Set.range v=E.toLinearMap '' (Set.range (edge s)) := by
    exact Set.range_comp (E.toLinearMap : G s → (Fin (14*s+3) → F)) (edge s)
  refine ⟨v,?_,?_,?_,fun k => (change_space E (edge s) k).trans (projective_iff s k)⟩
  · rw [ranges,←Submodule.map_span,total,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr E.surjective
  · simpa [Slot,Fintype.card_prod,Fintype.card_option,fano_counts.1]
  · refine ⟨(C s).map E.toEquiv.toEmbedding,?_,by simpa using (metrics s).2.1⟩
    simpa [D,v,map_map] using move_circuit E (shortest s)
end Green51OddSubdivision

#print axioms Green51OddSubdivision.change_space
#print axioms Green51OddSubdivision.move_circuit
#print axioms Green51OddSubdivision.ordinary_examples
