import Erdos722FieldImagesOfSublines
import Erdos722TenTestProjectiveCharts

/-! A chart with a normalized multiplicative finite part maps all circles
when the two scalar fields have the same finite order. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset OnePoint Matrix SublinePencils SublineEmbeddings ErasedDirections OffPencil
variable {K L : Type*} [Field K] [Field L]

theorem undo_field_chart (h : K →+* L) (s c : K) (sn : s≠0) (D : L) (dn : D≠0)
    (f : K → L) (rep : ∀ x : K,f (c+s*x)=f c+D*h x) :
    ∃ a b : L,a≠0 ∧ ∀ x : K,f x=a*h x+b := by
  have non := (map_ne_zero h).mpr sn
  refine ⟨D/h s,f c-(D/h s)*h c,div_ne_zero dn non,?_⟩
  intro x
  have arg : c+s*((x-c)/s)=x := by field_simp;ring
  have val := rep ((x-c)/s)
  rw [arg,map_div₀,map_sub] at val
  rw [val]
  ring

variable [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem all_of_field_chart (size : Nat.card E=Nat.card F) (u : OnePoint K ↪ OnePoint L)
    (hi : u ∞=∞) (h : K →+* L) (a b : L) (an : a≠0) (val : ∀ x : K,u (↑x)=↑(a*h x+b)) :
    ∀ B∈design E,B.map u∈design F := by
  let T := affineMatrix a b an
  have eq : u=(fieldEmbedding h).trans (MulAction.toPerm T).toEmbedding := by
    ext p
    cases p with
    | infty => exact hi.trans (affine_infty a b an).symm
    | coe x => exact (val x).trans (affine_finite a b an (h x)).symm
  intro B hb
  rw [eq,←Finset.map_map]
  exact moved_member F T _ (field_maps_block E F size h hb)

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.undo_field_chart
#print axioms Erdos722.QuadraticCircleRigidity.all_of_field_chart
