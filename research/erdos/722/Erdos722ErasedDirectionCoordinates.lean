import Erdos722ErasedDirectionPlaneClosure

/-! Coordinates adapted to a discarded affine direction. Two points
lie on a discarded parallel precisely when their coordinate sums agree. -/
namespace Erdos722.ErasedDirections
open SublinePencils
variable {K : Type*} [Field K]

def coord (E : Subfield K) (x d w : K) (i j : E) : K := x+((i+j:E):K)*w+(j:K)*d

theorem coord_secant (E : Subfield K) (x d w : K) (i j u v a : E) :
    coord E x d w (i+a*(u-i)) (j+a*(v-j))=
      coord E x d w i j+(a:K)*(coord E x d w u v-coord E x d w i j) := by
  simp only [coord,Subfield.coe_add,Subfield.coe_mul,Subfield.coe_sub]
  ring

theorem coord_direction (E : Subfield K) (x d w : K) (out : w∉axis E 0 d) (i j u v : E) :
    coord E x d w u v-coord E x d w i j∈axis E 0 d ↔ i+j=u+v := by
  constructor
  · rintro ⟨a,ha⟩
    by_contra ne
    let h := (u+v)-(i+j)
    have nz : (h:K)≠0 := fun hz ↦ ne (sub_eq_zero.mp (show (u+v)-(i+j)=0 from Subtype.ext hz)).symm
    apply out
    refine ⟨(a-v+j)/h,?_⟩
    rw [zero_add]
    dsimp only [coord] at ha
    simp only [Subfield.coe_add,zero_add] at ha
    push_cast
    field_simp
    dsimp only [h]
    push_cast
    linear_combination ha
  · intro eq
    refine ⟨v-j,?_⟩
    simp only [coord,eq,Subfield.coe_sub,zero_add]
    ring

theorem coord_injective (E : Subfield K) (x d w : K) (d0 : d≠0) (out : w∉axis E 0 d) :
    Function.Injective (fun z : E×E ↦ coord E x d w z.1 z.2) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq
  change coord E x d w i j=coord E x d w u v at eq
  have sums := (coord_direction E x d w out i j u v).mp (show _∈axis E 0 d from
    ⟨0,by rw [eq,sub_self];simp⟩)
  simp only [coord,sums,add_right_inj] at eq
  have y : j=v := Subtype.ext (mul_right_cancel₀ d0 eq)
  exact Prod.ext (by simpa [y] using sums) y

#print axioms coord
#print axioms coord_secant
#print axioms coord_direction
#print axioms coord_injective
end Erdos722.ErasedDirections
