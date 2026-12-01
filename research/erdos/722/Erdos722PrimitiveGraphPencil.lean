import Erdos722ScalarGraphBlockCount
import Erdos722ScalarGraphInterpolation
import Erdos722NineTestPencilCompletion

/-! The two extra scalar graphs are actual pencil blocks. Accepting
them determines the source field structure in the target chart. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint SublinePencils SublineEmbeddings TransversalGrids
open scoped Classical
variable {K L : Type*} [Field K] [Field L]

theorem graph_param_injective (E : Subfield K) (o v w : K) (pi : Function.Injective (point E o v w))
    (T : E → E) : Function.Injective (fun i ↦ point E o v w (i,T i)) :=
  fun i j eq ↦ congrArg Prod.fst (pi (a₁:=(i,T i)) (a₂:=(j,T j)) eq)

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem graph_pencil_subset (o v w : K) (pi : Function.Injective (point E o v w)) (a : E) :
    ∀ B∈graphTests (fun i j ↦ point E o v w (i,j)) a,B∈design E ∧ ∞∈B := by
  let g (i j : E) := point E o v w (i,j)
  have block (T : E → E) (st : straight E (fun i ↦ g i (T i))) :
      graphBlock g T∈design E ∧ ∞∈graphBlock g T :=
    ⟨straight_is_block E _ (graph_param_injective E o v w pi T) st,path_pole _⟩
  intro B hb
  rcases mem_insert.mp hb with rfl|h
  · apply block
    convert affine_param_straight E (o+w) (v+w) using 1
    funext i
    dsimp [g,point]
    ring
  rcases mem_insert.mp h with rfl|h
  · apply block
    convert affine_param_straight E o (v+(a:K)*w) using 1
    funext i
    dsimp [g,point]
    ring
  exact pencil_grid_subset E o v w pi B h

variable [CharP K 2] [CharP L 2]

omit [Fintype K] [DecidableEq K] in
theorem accepted_graph_coordinates (q : 2<Fintype.card E) (o v w : K)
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
  obtain ⟨σ,hσ⟩ := primitive_grid_coordinates F g grid (f.injective.comp pi) c c0 c1 a gen
    (line _ (mem_insert_self ..)) (line _ (mem_insert_of_mem (mem_insert_self ..)))
  exact ⟨σ,_,_,_,hσ⟩

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.graph_param_injective
#print axioms Erdos722.ScalarGraphTests.graph_pencil_subset
#print axioms Erdos722.ScalarGraphTests.accepted_graph_coordinates
