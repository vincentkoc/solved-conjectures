import Erdos722NineTestPencilCompletion
import Erdos722TestBlocksInCharts

/-! Transport the row-column-diagonal test family to any projective
pole and compare its actual blocks to the full canonical pencil. -/
namespace Erdos722.TransversalGrids
open Finset Matrix OnePoint SublinePencils SublineEmbeddings ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) [Fintype E]

noncomputable def gridAt (a : GL (Fin 2) K) (o v w : K) :=
  (gridBlocks (fun i j : E ↦ point E o v w (i,j))).image (move a)

omit [Fintype K] in
theorem moved_grid_size (a : GL (Fin 2) K) (o v w : K) (pinj : Function.Injective (point E o v w)) :
    (gridAt E a o v w).card=2*Fintype.card E+1 := by
  rw [gridAt,card_image_of_injective _ (fun B C eq ↦ (move_cancel a B).symm.trans ((congrArg (move a⁻¹) eq).trans (move_cancel a C)))]
  exact grid_block_count _ pinj

theorem chart_grid_in_pencil (a : GL (Fin 2) K) (o v w : K) (pinj : Function.Injective (point E o v w)) :
    gridAt E a o v w⊆poleBlocks E (a • ∞) := by
  intro B hB
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
  obtain ⟨dm,ci⟩ := pencil_grid_subset E o v w pinj C hC
  exact mem_filter.mpr ⟨sends_projective E a ∞ C dm ci,(move_mem a C ∞).mpr ci⟩

variable [CharP K 2] [CharP L 2] (F : Subfield L) [Fintype F]

theorem pointed_grid_iff (order : Fintype.card E=4) (a : GL (Fin 2) K) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈gridAt E a o v w,B.map u∈design F) ↔ mapsPencil E F u (a • ∞) := by
  constructor
  · intro accept
    let ua := (MulAction.toPerm a).toEmbedding.trans u
    have pass : gridPass E F o v w ua := by
      intro C hc
      have mem : move a C∈gridAt E a o v w := mem_image.mpr ⟨C,hc,rfl⟩
      simpa only [move,Finset.map_map,ua] using accept _ mem
    have full := (grid_pass_iff E F order o v w basis ua).mp pass
    intro B hb inc
    let inv : OnePoint K ↪ OnePoint K := (MulAction.toPerm a⁻¹).toEmbedding
    have back := sends_projective E a⁻¹ _ B hb inc
    have pole : ∞∈B.map inv := mem_map.mpr ⟨a • ∞,inc,inv_smul_smul a _⟩
    have image := full (B.map inv) back pole
    have eq : inv.trans ua=u := Function.Embedding.ext fun p ↦ congrArg u (smul_inv_smul a p)
    rwa [Finset.map_map,eq] at image
  · intro full B hb
    obtain ⟨dm,bi⟩ := mem_filter.mp (chart_grid_in_pencil E a o v w basis.1 hb)
    exact full B dm bi

#print axioms gridAt
#print axioms moved_grid_size
#print axioms chart_grid_in_pencil
#print axioms pointed_grid_iff
end Erdos722.TransversalGrids
