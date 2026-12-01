import Erdos722OneCirclePropagation
import Erdos722PointedNineBlockCharts

/-! The nine pencil tests and the one prescribed circle off the pole
may be transported independently of the target injection. -/
namespace Erdos722.OffPencil
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem moved_member (a : GL (Fin 2) K) (B : Finset (OnePoint K)) (hB : B∈design E) :
    move a B∈design E := by
  have st := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by rw [st.1 _ hB];omega)
  exact sends_projective E a x B hB hx

theorem moved_member_iff (a : GL (Fin 2) K) (B : Finset (OnePoint K)) :
    move a B∈design E ↔ B∈design E := by
  refine ⟨fun h ↦ ?_,moved_member E a B⟩
  simpa only [move_cancel] using moved_member E a⁻¹ _ h

omit [Fintype L] in
theorem frame_to_infty (p : OnePoint L) : ∃ b : GL (Fin 2) L,b • p=∞ := by
  cases p with
  | infty => exact ⟨1,one_smul _ _⟩
  | coe x => exact ⟨HoleGeometry.reciprocalChart x,HoleGeometry.chart_pole x⟩

variable [CharP K 2] [CharP L 2]

theorem ten_test_chart_iff (order : Fintype.card E=4) (a : GL (Fin 2) K) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (A : Finset (OnePoint K))
    (ha : A∈design E) (finite : a • ∞∉A) (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈insert A (gridAt E a o v w),B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F := by
  constructor
  · intro test
    obtain ⟨b,top⟩ := frame_to_infty (u (a • ∞))
    let g := ((MulAction.toPerm a).toEmbedding.trans u).trans (MulAction.toPerm b).toEmbedding
    have exchange (C : Finset (OnePoint K)) : C.map g=move b ((move a C).map u) := by
      simp only [g,move,Finset.map_map]
    have accept (C : Finset (OnePoint K)) : C.map g∈design F ↔ (move a C).map u∈design F := by
      rw [exchange,moved_member_iff]
    have grid : gridPass E F o v w g := fun C hC ↦ (accept C).mpr
      (test _ (mem_insert_of_mem (mem_image.mpr ⟨C,hC,rfl⟩)))
    let A' := move a⁻¹ A
    have eqA : move a A'=A := by simpa only [A',inv_inv] using move_cancel a⁻¹ A
    have fa : ∞∉A' := fun h ↦ finite (eqA ▸ (move_mem a A' ∞).mpr h)
    have accA : A'.map g∈design F := (accept _).mpr (eqA ▸ test _ (mem_insert_self ..))
    have all := normalized_ten_tests E F order o v w basis g top grid A' (moved_member E a⁻¹ A ha) fa accA
    intro B hb
    have h := (accept _).mp (all _ (moved_member E a⁻¹ B hb))
    simpa only [show move a (move a⁻¹ B)=B by simpa only [inv_inv] using move_cancel a⁻¹ B] using h
  · intro full B hB
    rcases mem_insert.mp hB with rfl|grid
    · exact full _ ha
    · exact full _ (mem_filter.mp (chart_grid_in_pencil E a o v w basis.1 grid)).1

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.ten_test_chart_iff
