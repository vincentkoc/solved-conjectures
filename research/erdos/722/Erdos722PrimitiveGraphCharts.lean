import Erdos722PrimitiveCirclePropagation
import Erdos722TenTestProjectiveCharts

/-! Move the scalar grid to a prescribed pole. The same source-side
tests and off-pole circle work for every target and every injection. -/
namespace Erdos722.ScalarGraphTests
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

noncomputable def graphAt (g : GL (Fin 2) K) (o v w : K) (a : E) :=
  (graphTests (fun i j ↦ point E o v w (i,j)) a).image (move g)

omit [Fintype K] in
theorem graph_at_count (g : GL (Fin 2) K) (o v w : K) (pi : Function.Injective (point E o v w))
    (a : E) (az : a≠0) (ao : a≠1) : (graphAt E g o v w a).card=2*Fintype.card E+3 := by
  rw [graphAt,card_image_of_injective _ (fun B C eq ↦ (move_cancel g B).symm.trans ((congrArg (move g⁻¹) eq).trans (move_cancel g C)))]
  exact graph_test_count _ pi a az ao

theorem graph_at_pencil (g : GL (Fin 2) K) (o v w : K) (pi : Function.Injective (point E o v w))
    (a : E) : graphAt E g o v w a⊆poleBlocks E (g • ∞) := by
  intro B hB
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
  obtain ⟨dm,ci⟩ := graph_pencil_subset E o v w pi a C hC
  exact mem_filter.mpr ⟨moved_member E g _ dm,(move_mem g C ∞).mpr ci⟩

variable [CharP K 2] [CharP L 2]

theorem primitive_chart_iff (q : 2<Fintype.card E) (g : GL (Fin 2) K) (o v w : K)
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
    have all := normalized_primitive_tests E F q o v w basis a gen h top grid A' (moved_member E g⁻¹ A ha) fa acceptA
    intro B hb
    have keep := (accept _).mp (all _ (moved_member E g⁻¹ B hb))
    simpa only [show move g (move g⁻¹ B)=B by simpa only [inv_inv] using move_cancel g⁻¹ B] using keep
  · intro full B hB
    rcases mem_insert.mp hB with rfl|grid
    · exact full _ ha
    · exact full _ (mem_filter.mp (graph_at_pencil E g o v w basis.1 a grid)).1

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.graphAt
#print axioms Erdos722.ScalarGraphTests.graph_at_count
#print axioms Erdos722.ScalarGraphTests.graph_at_pencil
#print axioms Erdos722.ScalarGraphTests.primitive_chart_iff
