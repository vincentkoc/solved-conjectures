import Erdos722VisiblePencilSecants
import Erdos722TwoPencilEmbeddings

/-! Completion of the actual Steiner block pencil needs no target
normalization and no hypothesis on the target scalar order. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem fixed_infty_completion (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hi : u ∞=∞) (d : K) (d0 : d≠0) (test : partialPencil E F u d) : mapsPencil E F u ∞ := by
  obtain ⟨f,hf⟩ := affine_injection hi
  obtain ⟨c,c0,c1⟩ := third_of_card ec (0:E) 1
  have eq := partial_pencil_orders E F ep u d d0 test
  exact secants_full_pencil E F hi hf (repair_parallel_class E F f d ep eq c c0 c1 (partial_secants E F hi hf d test))

theorem partial_pencil_iff (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (d : K) (d0 : d≠0) : partialPencil E F u d ↔ mapsPencil E F u ∞ := by
  refine ⟨?_,fun h B hB bi _ ↦ h B hB bi⟩
  intro test
  have move (z : OnePoint L) : ∃ b : GL (Fin 2) L,b • z=∞ := by
    cases z with
    | infty => exact ⟨1,one_smul _ _⟩
    | coe z => exact ⟨HoleGeometry.reciprocalChart z,HoleGeometry.chart_pole z⟩
  obtain ⟨b,bi⟩ := move (u ∞)
  let v := u.trans (MulAction.toPerm b).toEmbedding
  have test' : partialPencil E F v d := by
    intro B hB hi vis
    have h := sends_projective F b (u ∞) _ (test B hB hi vis) ((mem_map' u).mpr hi)
    simpa only [Finset.map_map,v] using h
  have full := fixed_infty_completion E F ep ec v bi d d0 test'
  intro B hB hi
  have pass := sends_projective F b⁻¹ (v ∞) _ (full B hB hi) ((mem_map' v).mpr hi)
  have eq : v.trans (MulAction.toPerm b⁻¹).toEmbedding=u := Function.Embedding.ext fun p ↦ inv_smul_smul b (u p)
  rwa [Finset.map_map,eq] at pass

#print axioms fixed_infty_completion
#print axioms partial_pencil_iff
end Erdos722.ErasedDirections
