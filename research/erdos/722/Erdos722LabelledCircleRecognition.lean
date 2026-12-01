import Erdos722LabelledSublinePencils

/-! Transport an arbitrary block-recognition family through independent
point labellings of the source and target projective lines. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint SublinePencils
variable {K L V W : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable [Fintype V] [Fintype W] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem label_circle_tests (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (T : Finset (Finset (OnePoint K)))
    (sub : T⊆design E) (test : ∀ h : OnePoint K ↪ OnePoint L,
      (∀ B∈T,B.map h∈design F) ↔ ∀ B∈design E,B.map h∈design F) :
    ∃ S⊆Sublines.blocks E.subtype l,S.card=T.card ∧ ∀ u : V ↪ W,
      (∀ B∈S,B.map u∈Sublines.blocks F.subtype m) ↔
        ∀ B∈Sublines.blocks E.subtype l,B.map u∈Sublines.blocks F.subtype m := by
  let S := T.map l.finsetCongr.symm.toEmbedding
  have mem (B : Finset V) : B∈S ↔ B.map l.toEmbedding∈T := by
    change B∈T.map l.finsetCongr.symm.toEmbedding ↔ l.finsetCongr B∈T
    have h := (Finset.mem_map' (s:=T) l.finsetCongr.symm.toEmbedding (a:=l.finsetCongr B))
    simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using h
  have subset : S⊆Sublines.blocks E.subtype l := fun B hb ↦ (labelled_block_iff E l B).mpr (sub ((mem B).mp hb))
  refine ⟨S,subset,Finset.card_map _,?_⟩
  intro u
  let h := (l.symm.toEmbedding.trans u).trans m.toEmbedding
  have square (B : Finset V) : (B.map u).map m.toEmbedding=(B.map l.toEmbedding).map h := by
    rw [Finset.map_map,Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun x ↦ by simp [h]
  constructor
  · intro tests B hb
    have tc (C : Finset (OnePoint K)) (hc : C∈T) : C.map h∈design F := by
      let A := l.finsetCongr.symm C
      have cancel : A.map l.toEmbedding=C := l.finsetCongr.apply_symm_apply C
      have hm := (labelled_block_iff F m _).mp (tests A ((mem A).mpr (cancel ▸ hc)))
      rwa [square,cancel] at hm
    apply (labelled_block_iff F m _).mpr
    rw [square]
    exact (test h).mp tc _ ((labelled_block_iff E l _).mp hb)
  · exact fun all B hb ↦ all B (subset hb)

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.label_circle_tests
