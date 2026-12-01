import Erdos722FitThreeGridLines

/-! Of the nine tests through one pole, at most three can pass through
another prescribed point. Every prescribed triple of shared blocks
can be made to occur in the same nine-test chart. -/
namespace Erdos722.TransversalGrids
open Finset Matrix OnePoint SublinePencils ErasedDirections
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

omit [Fintype K] in
theorem chart_affine_anchor (a : GL (Fin 2) K) (s : OnePoint K) (ne : a • ∞≠s) :
    ∃ o : K,a • (↑o : OnePoint K)=s := by
  cases eq : a⁻¹ • s with
  | infty => exact False.elim (ne (by rw [←eq,smul_inv_smul]))
  | coe x => exact ⟨x,by rw [←eq,smul_inv_smul]⟩

theorem shared_grid_bound (a : GL (Fin 2) K) (o u v : K) (basis : Function.Bijective (point E o u v))
    (s : OnePoint K) (ne : a • ∞≠s) : (gridAt E a o u v ∩ poleBlocks E s).card≤3 := by
  let g (i j : E) := point E o u v (i,j)
  obtain ⟨x,hx⟩ := chart_affine_anchor a s ne
  obtain ⟨⟨i,j⟩,coord⟩ := basis.2 x
  have anchor : a • (↑(g i j) : OnePoint K)=s := (congrArg (fun z : K ↦ a • (↑z : OnePoint K)) coord).trans hx
  let T : Finset (Finset (OnePoint K)) := {move a (rowBlock g j),move a (colBlock g i),move a (diagonalBlock g)}
  have sub : gridAt E a o u v ∩ poleBlocks E s⊆T := by
    intro B hb
    obtain ⟨inGrid,inPencil⟩ := mem_inter.mp hb
    obtain ⟨C,hC,rfl⟩ := mem_image.mp inGrid
    have contains := (move_mem a C _).mp (anchor ▸ (mem_filter.mp inPencil).2)
    have indices := incidence_coordinates g basis.1 i j
    rcases (grid_membership g).mp hC with rfl|⟨k,rfl⟩|⟨k,rfl⟩
    · simp [T]
    · rw [←(indices.1 k).mp contains];simp [T]
    · rw [←(indices.2.1 k).mp contains];simp [T]
  exact (card_le_card sub).trans card_le_three

theorem three_in_chart (square : Fintype.card K=Fintype.card E*Fintype.card E)
    (a : GL (Fin 2) K) (s : OnePoint K) (ne : a • ∞≠s) (T : Finset (Finset (OnePoint K)))
    (size : T.card=3) (inside : T⊆poleBlocks E (a • ∞) ∩ poleBlocks E s) :
    ∃ o u v : K,Function.Bijective (point E o u v) ∧ T⊆gridAt E a o u v := by
  obtain ⟨o,ho⟩ := chart_affine_anchor a s ne
  let P := T.image (move a⁻¹)
  have cancel (B : Finset (OnePoint K)) : move a (move a⁻¹ B)=B := by simpa only [inv_inv] using move_cancel a⁻¹ B
  have p3 : P.card=3 := (card_image_of_injective _ (fun B C eq ↦ (cancel B).symm.trans ((congrArg (move a) eq).trans (cancel C)))).trans size
  obtain ⟨A,B,C,ab,ac,bc,form⟩ := card_eq_three.mp p3
  have data (D : Finset (OnePoint K)) (hD : D∈({A,B,C} : Finset _)) : D∈design E ∧ ∞∈D ∧ (↑o : OnePoint K)∈D := by
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp (show D∈P from form ▸ hD)
    obtain ⟨qa,qs⟩ := mem_inter.mp (inside hQ)
    obtain ⟨dm,pi⟩ := mem_filter.mp qa
    have os := ho ▸ (mem_filter.mp qs).2
    exact ⟨sends_projective E a⁻¹ _ Q dm pi,by simpa only [inv_smul_smul] using (move_mem a⁻¹ Q _).mpr pi,
      by simpa only [inv_smul_smul] using (move_mem a⁻¹ Q _).mpr os⟩
  obtain ⟨u,v,basis,fit⟩ := fit_three_blocks E square o A B C ab ac bc data
  refine ⟨o,u,v,basis,?_⟩
  intro Q hQ
  exact mem_image.mpr ⟨_,fit (form ▸ mem_image_of_mem (move a⁻¹) hQ),cancel Q⟩

#print axioms chart_affine_anchor
#print axioms shared_grid_bound
#print axioms three_in_chart
end Erdos722.TransversalGrids
