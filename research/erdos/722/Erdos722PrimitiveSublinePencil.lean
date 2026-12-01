import Erdos722PrimitiveGraphCharts

/-! Injections passing just the chosen through-pole tests preserve the
whole pencil, independently of what they do to the other circles. -/
namespace Erdos722.ScalarGraphTests
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable [CharP K 2] [CharP L 2] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem primitive_pencil_iff (q : 2<Fintype.card E) (g : GL (Fin 2) K) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (a : E) (gen : ∀ x : E,x≠0 → ∃ n : ℕ,a^n=x)
    (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈graphAt E g o v w a,B.map u∈design F) ↔ mapsPencil E F u (g • ∞) := by
  constructor
  · intro test
    obtain ⟨b,top⟩ := frame_to_infty (u (g • ∞))
    let h := ((MulAction.toPerm g).toEmbedding.trans u).trans (MulAction.toPerm b).toEmbedding
    have accept (C : Finset (OnePoint K)) : C.map h∈design F ↔ (move g C).map u∈design F := by
      rw [show C.map h=move b ((move g C).map u) by simp only [h,move,Finset.map_map],moved_member_iff]
    have grid (C) (hC : C∈graphTests (fun i j ↦ point E o v w (i,j)) a) : C.map h∈design F :=
      (accept C).mpr (test _ (mem_image.mpr ⟨C,hC,rfl⟩))
    have hi : h ∞=∞ := top
    obtain ⟨f,hf⟩ := affine_injection hi
    obtain ⟨σ,O,V,W,rep⟩ := accepted_graph_coordinates E F q o v w basis.1 a gen h f hi hf grid
    have pencil := secants_full_pencil E F hi hf (fun x y _ ↦ scalar_chart_secants E F o v w O V W basis.2 f σ rep x y)
    intro B hb inc
    have ci : ∞∈move g⁻¹ B := by simpa only [inv_smul_smul] using (move_mem g⁻¹ B (g • ∞)).mpr inc
    have keep := (accept _).mp (pencil _ (moved_member E g⁻¹ B hb) ci)
    simpa only [show move g (move g⁻¹ B)=B by simpa only [inv_inv] using move_cancel g⁻¹ B] using keep
  · intro full B hB
    obtain ⟨dm,ci⟩ := mem_filter.mp (graph_at_pencil E g o v w basis.1 a hB)
    exact full B dm ci

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.primitive_pencil_iff
