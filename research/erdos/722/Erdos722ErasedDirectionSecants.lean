import Erdos722ErasedDirectionPlaneBijection
import Erdos722SubfieldLineAdditivity

/-! Basic cardinality and incidence of the target secant used to
restore an omitted line. -/
namespace Erdos722.ErasedDirections
open Set SublinePencils
variable {K : Type*} [Field K]

theorem line_from_base (E : Subfield K) (x y z : K) :
    z∈line E x y ↔ z-x∈axis E 0 (y-x) := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by rw [ha];ring⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by linear_combination ha⟩

theorem reverse_secant (E : Subfield K) {x y z : K} (ne : z≠x) (onLine : z∈line E x y) :
    y∈line E x z := by
  obtain ⟨a,ha⟩ := onLine
  have nz : (a:K)≠0 := fun h ↦ ne (by simpa [h] using ha)
  exact ⟨a⁻¹,by rw [ha];push_cast;field_simp;ring⟩

theorem axis_same (E : Subfield K) {u d : K} (nz : u≠0) (hu : u∈axis E 0 d) :
    axis E 0 u=axis E 0 d := by
  have back : d∈line E 0 u := reverse_secant E nz (by simpa only [line,sub_zero] using hu)
  exact Set.Subset.antisymm (axis_nested hu) (axis_nested (by simpa only [line,sub_zero] using back))

theorem affine_line_size (E : Subfield K) {x y : K} (ne : x≠y) : (line E x y).ncard=Nat.card E := by
  let g (a : E) := x+(a:K)*(y-x)
  have inj : Function.Injective g := by
    intro a b eq
    change x+(a:K)*(y-x)=x+(b:K)*(y-x) at eq
    exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel eq))
  have eq : line E x y=range g := by
    ext z
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨a,ha.symm⟩,fun ⟨a,ha⟩ ↦ ⟨a,ha.symm⟩⟩
  rw [eq,ncard_range_of_injective inj]

#print axioms line_from_base
#print axioms reverse_secant
#print axioms axis_same
#print axioms affine_line_size
end Erdos722.ErasedDirections
