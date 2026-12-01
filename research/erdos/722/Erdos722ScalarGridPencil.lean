import Erdos722NineGridTestBlocks

/-! The nine grid tests are actual blocks through infinity in the
subline design determined by the two-dimensional scalar chart. -/
namespace Erdos722.TransversalGrids
open Set Finset OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K]
variable (E : Subfield K)

theorem affine_param_straight (a w : K) : straight E (fun t : E ↦ a+(t:K)*w) := by
  intro i j ne
  ext y
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨(k-i)/(j-i),?_⟩
    have h : (j:K)-(i:K)≠0 := sub_ne_zero.mpr (fun eq ↦ ne (Subtype.ext eq.symm))
    push_cast
    field_simp
    ring
  · rintro ⟨t,rfl⟩
    exact ⟨i+t*(j-i),by push_cast;ring⟩

theorem affine_grid_straight (o u v : K) : gridTests E (fun i j : E ↦ point E o u v (i,j)) := by
  refine ⟨fun j ↦ ?_,fun i ↦ ?_,?_⟩
  · convert affine_param_straight E (o+(j:K)*v) u using 1
    funext t
    dsimp [point];ring
  · exact affine_param_straight E (o+(i:K)*u) v
  · convert affine_param_straight E o (u+v) using 1
    funext t
    dsimp [point];ring

variable [DecidableEq K] [Fintype K] [Fintype E]

theorem pencil_grid_subset (o u v : K) (inj : Function.Injective (point E o u v)) :
    ∀ B∈gridBlocks (fun i j : E ↦ point E o u v (i,j)),B∈design E ∧ ∞∈B := by
  let g (i j : E) := point E o u v (i,j)
  have st := affine_grid_straight E o u v
  intro B hb
  rcases (grid_membership g).mp hb with eq|⟨j,eq⟩|⟨i,eq⟩
  · subst B
    exact ⟨straight_is_block E _ (fun i j h ↦ congrArg Prod.fst (inj (a₁:=(i,i)) (a₂:=(j,j)) h)) st.2.2,path_pole _⟩
  · subst B
    exact ⟨straight_is_block E _ (fun a b h ↦ congrArg Prod.fst (inj (a₁:=(a,j)) (a₂:=(b,j)) h)) (st.1 j),path_pole _⟩
  · subst B
    exact ⟨straight_is_block E _ (fun a b h ↦ congrArg Prod.snd (inj (a₁:=(i,a)) (a₂:=(i,b)) h)) (st.2.1 i),path_pole _⟩

#print axioms affine_param_straight
#print axioms affine_grid_straight
#print axioms pencil_grid_subset
end Erdos722.TransversalGrids
