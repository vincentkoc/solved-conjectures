import Erdos722EquivariantTestAveraging
import Erdos722TenTestProjectiveCharts

/-! The general linear group acts transitively on the scalar sublines. Its
orbit averages therefore apply with the actual number of source circles. -/
namespace Erdos722.CircleTestDistance
open Finset Matrix OnePoint SublinePencils OffPencil ErasedDirections
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

omit [Fintype K] in
theorem move_product (g h : GL (Fin 2) K) (B : Finset (OnePoint K)) :
    move (g*h) B=move g (move h B) := by
  simp only [move,Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun x ↦ mul_smul g h x

omit [Fintype K] in
theorem move_identity (B : Finset (OnePoint K)) : move (1 : GL (Fin 2) K) B=B := by
  have eq : (MulAction.toPerm (1 : GL (Fin 2) K)).toEmbedding=Function.Embedding.refl (OnePoint K) :=
    Function.Embedding.ext fun x ↦ one_smul (GL (Fin 2) K) x
  simp only [move,eq,map_refl]

variable (E : Subfield K) [Fintype E]
omit [Fintype K] in
theorem move_subline (h g : GL (Fin 2) K) :
    move h (Sublines.subline E.subtype (Equiv.refl _) g)=Sublines.subline E.subtype (Equiv.refl _) (h*g) := by
  classical
  unfold move Sublines.subline
  rw [map_eq_image,image_image]
  congr 1
  funext x
  exact (mul_smul h g _).symm

theorem circle_transitive (A : Finset (OnePoint K)) (ha : A∈design E) (B : Finset (OnePoint K)) (hb : B∈design E) :
    ∃ g : GL (Fin 2) K,move g A=B := by
  classical
  simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and] at ha hb
  obtain ⟨g,rfl⟩ := ha
  obtain ⟨h,rfl⟩ := hb
  exact ⟨h*g⁻¹,by rw [move_subline,inv_mul_cancel_right]⟩

theorem circle_balance (A : Finset (OnePoint K)) (ha : A∈design E) (B : Finset (OnePoint K)) (hb : B∈design E) :
    (design E).card*fiberSize move A B=Fintype.card (GL (Fin 2) K) := by
  exact fiber_balance (design E) move (moved_member E)
    (fun X _ Y hY Z hZ ↦ uniform_fibers _ move move_product move_identity (circle_transitive E) X Y hY Z hZ) ha hb

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.move_product
#print axioms Erdos722.CircleTestDistance.move_identity
#print axioms Erdos722.CircleTestDistance.move_subline
#print axioms Erdos722.CircleTestDistance.circle_transitive
#print axioms Erdos722.CircleTestDistance.circle_balance
