import Erdos722PrimitiveGraphPencil
import Erdos722FixedPointFreeGraphTranslations

/-! The selected pencil tests recover semilinear coordinates in every characteristic. -/
namespace Erdos722.QuadraticCircleRigidity
open ScalarGraphTests
open Finset OnePoint SublinePencils SublineEmbeddings TransversalGrids
open scoped Classical
variable {K L : Type*} [Field K] [Field L]

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

omit [Fintype K] [DecidableEq K] in
theorem graph_coordinates (q : 2<Fintype.card E) (o v w : K)
    (pi : Function.Injective (point E o v w)) (a : E) (gen : ∀ x : E,x≠0 → ∃ n : ℕ,a^n=x)
    (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))
    (tests : ∀ B∈graphTests (fun i j ↦ point E o v w (i,j)) a,B.map u∈design F) :
    ∃ (σ : E ≃+* F) (O V W : L),∀ i j : E,f (point E o v w (i,j))=point F O V W (σ i,σ j) := by
  let g (i j : E) := f (point E o v w (i,j))
  have full : gridPass E F o v w u := fun B h ↦ tests B (mem_insert_of_mem (mem_insert_of_mem h))
  have grid := accepted_grid_lines E F o v w pi u f hi hf full
  have line (T : E → E) (h : graphBlock (fun i j ↦ point E o v w (i,j)) T∈
      graphTests (fun i j ↦ point E o v w (i,j)) a) :=
    straight_of_image_block F _ (graph_param_injective E o v w pi T) u f hi hf (tests _ h)
  obtain ⟨c,c0,c1⟩ := third_of_card (V:=E) q 0 1
  obtain ⟨σ,hσ⟩ := arbitrary_scalar_grid F g grid (f.injective.comp pi) c c0 c1 a gen
    (line _ (mem_insert_self ..)) (line _ (mem_insert_of_mem (mem_insert_self ..)))
  exact ⟨σ,_,_,_,hσ⟩

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.graph_coordinates
