import Erdos722QuadraticGraphCircleRecognition
import Erdos722PrimitiveGraphCharts

/-! The prescribed tests can be moved to any pole before the target
scalar field and the injection are chosen. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil ScalarGraphTests
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem quadratic_pencil_iff (q : 2<Fintype.card E) (g : GL (Fin 2) K) (o v w : K)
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
    obtain ⟨σ,O,V,W,rep⟩ := QuadraticCircleRigidity.graph_coordinates E F q o v w basis.1 a gen h f hi hf grid
    have pencil := secants_full_pencil E F hi hf (fun x y _ ↦ scalar_chart_secants E F o v w O V W basis.2 f σ rep x y)
    intro B hb inc
    have ci : ∞∈move g⁻¹ B := by simpa only [inv_smul_smul] using (move_mem g⁻¹ B (g • ∞)).mpr inc
    have keep := (accept _).mp (pencil _ (moved_member E g⁻¹ B hb) ci)
    simpa only [show move g (move g⁻¹ B)=B by simpa only [inv_inv] using move_cancel g⁻¹ B] using keep
  · intro full B hB
    obtain ⟨dm,ci⟩ := mem_filter.mp (graph_at_pencil E g o v w basis.1 a hB)
    exact full B dm ci

theorem quadratic_chart_iff (q : 2<Fintype.card E) (g : GL (Fin 2) K) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (a : E) (gen : ∀ x : E,x≠0 → ∃ n : ℕ,a^n=x)
    (A : Finset (OnePoint K)) (ha : A∈design E) (finite : g • ∞∉A) (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈insert A (graphAt E g o v w a),B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F := by
  constructor
  · intro test
    obtain ⟨b,top⟩ := frame_to_infty (u (g • ∞))
    let h := ((MulAction.toPerm g).toEmbedding.trans u).trans (MulAction.toPerm b).toEmbedding
    have exchange (C : Finset (OnePoint K)) : C.map h=move b ((move g C).map u) := by
      simp only [h,move,Finset.map_map]
    have accept (C : Finset (OnePoint K)) : C.map h∈design F ↔ (move g C).map u∈design F := by
      rw [exchange,moved_member_iff]
    have grid (C) (hC : C∈graphTests (fun i j ↦ point E o v w (i,j)) a) : C.map h∈design F :=
      (accept C).mpr (test _ (mem_insert_of_mem (mem_image.mpr ⟨C,hC,rfl⟩)))
    let A' := move g⁻¹ A
    have eqA : move g A'=A := by simpa only [A',inv_inv] using move_cancel g⁻¹ A
    have fa : ∞∉A' := fun ci ↦ finite (eqA ▸ (move_mem g A' ∞).mpr ci)
    have acceptA := (accept A').mpr (eqA ▸ test _ (mem_insert_self ..))
    have all := normalized_graph_circle E F q o v w basis a gen h top grid A' (moved_member E g⁻¹ A ha) fa acceptA
    intro B hb
    have keep := (accept _).mp (all _ (moved_member E g⁻¹ B hb))
    simpa only [show move g (move g⁻¹ B)=B by simpa only [inv_inv] using move_cancel g⁻¹ B] using keep
  · intro full B hB
    rcases mem_insert.mp hB with rfl|grid
    · exact full _ ha
    · exact full _ (mem_filter.mp (graph_at_pencil E g o v w basis.1 a grid)).1

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.quadratic_pencil_iff
#print axioms Erdos722.QuadraticCircleRigidity.quadratic_chart_iff
