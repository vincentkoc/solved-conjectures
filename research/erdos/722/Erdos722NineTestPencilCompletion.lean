import Erdos722ScalarGridPencil

/-! The nine blocks in one scalar-square chart recover every block
through its pole for an injection into any finite binary field. -/
namespace Erdos722.TransversalGrids
open Set Finset Matrix OnePoint SublinePencils SublineEmbeddings ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

def gridPass (o v w : K) (u : OnePoint K ↪ OnePoint L) : Prop :=
  ∀ B∈gridBlocks (fun i j : E ↦ point E o v w (i,j)),B.map u∈design F

omit [CharP K 2] [CharP L 2] [DecidableEq K] [Fintype K] in
theorem accepted_grid_lines (o v w : K) (pinj : Function.Injective (point E o v w))
    (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))
    (pass : gridPass E F o v w u) : gridTests F (fun i j : E ↦ f (point E o v w (i,j))) := by
  let g (i j : E) := point E o v w (i,j)
  refine ⟨fun j ↦ ?_,fun i ↦ ?_,?_⟩
  · apply straight_of_image_block F _ (fun a b h ↦ congrArg Prod.fst (pinj (a₁:=(a,j)) (a₂:=(b,j)) h)) u f hi hf
    exact pass _ ((grid_membership g).mpr (Or.inr (Or.inl ⟨j,rfl⟩)))
  · apply straight_of_image_block F _ (fun a b h ↦ congrArg Prod.snd (pinj (a₁:=(i,a)) (a₂:=(i,b)) h)) u f hi hf
    exact pass _ ((grid_membership g).mpr (Or.inr (Or.inr ⟨i,rfl⟩)))
  · apply straight_of_image_block F _ (fun a b h ↦ congrArg Prod.fst (pinj (a₁:=(a,a)) (a₂:=(b,b)) h)) u f hi hf
    exact pass _ ((grid_membership g).mpr (Or.inl rfl))

theorem normalized_grid_completion (order : Fintype.card E=4) (o v w : K) (basis : Function.Bijective (point E o v w))
    (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞) (pass : gridPass E F o v w u) : mapsPencil E F u ∞ := by
  obtain ⟨f,hf⟩ := affine_injection hi
  let g (i j : E) := f (point E o v w (i,j))
  have gin : Function.Injective (fun z : E×E ↦ g z.1 z.2) := f.injective.comp basis.1
  have grid := accepted_grid_lines E F o v w basis.1 u f hi hf pass
  apply secants_full_pencil E F hi hf
  intro x y _
  obtain ⟨a,rfl⟩ := basis.2 x
  obtain ⟨b,rfl⟩ := basis.2 y
  rw [←four_grid_lines F order g gin grid a b]
  ext z
  constructor
  · rintro ⟨l,⟨k,hk⟩,rfl⟩
    exact ⟨k,congrArg f ((point_blend E o v w a b k).trans hk.symm)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,⟨k,point_blend E o v w a b k⟩,rfl⟩

theorem grid_pass_iff (order : Fintype.card E=4) (o v w : K) (basis : Function.Bijective (point E o v w))
    (u : OnePoint K ↪ OnePoint L) : gridPass E F o v w u ↔ mapsPencil E F u ∞ := by
  constructor
  · intro pass
    obtain ⟨b,move⟩ : ∃ b : GL (Fin 2) L,b • u ∞=∞ := by
      cases eq : u ∞ with
      | infty => exact ⟨1,one_smul _ _⟩
      | coe x => exact ⟨HoleGeometry.reciprocalChart x,HoleGeometry.chart_pole x⟩
    let v' := u.trans (MulAction.toPerm b).toEmbedding
    have pass' : gridPass E F o v w v' := by
      intro B hb
      have pole := (pencil_grid_subset E o v w basis.1 B hb).2
      have h := sends_projective F b (u ∞) _ (pass B hb) ((mem_map' u).mpr pole)
      simpa only [v',Finset.map_map] using h
    have full := normalized_grid_completion E F order o v w basis v' move pass'
    intro B hb pole
    have h := sends_projective F b⁻¹ (v' ∞) _ (full B hb pole) ((mem_map' v').mpr pole)
    have eq : v'.trans (MulAction.toPerm b⁻¹).toEmbedding=u := Function.Embedding.ext fun p ↦ inv_smul_smul b (u p)
    rwa [Finset.map_map,eq] at h
  · intro all B hb
    obtain ⟨h,pole⟩ := pencil_grid_subset E o v w basis.1 B hb
    exact all B h pole

#print axioms gridPass
#print axioms accepted_grid_lines
#print axioms normalized_grid_completion
#print axioms grid_pass_iff
end Erdos722.TransversalGrids
