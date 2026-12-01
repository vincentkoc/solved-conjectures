import Erdos722CayleyCircleResidual
import Erdos722QuadraticScalarExtension

/-! For a normalized semilinear injection, going through a reciprocal
chart converts the source quadratic equation to an observable sum. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset
open scoped Classical
variable {K L : Type*} [Field K] [Field L] (E : Subfield K) (F : Subfield L)

theorem reciprocal_coordinates (σ : E ≃+* F) (f : K →+ L) (one : f 1=1)
    (scale : ∀ (u : E) (x : K),f ((u:K)*x)=(σ u:L)*f x) (a : K) (outside : a∉E) (t n : E)
    (relation : a^2=(t:K)*a-(n:K)) (u : E) :
    (f (((u:K)-((t:K)-a))⁻¹))⁻¹=inverseParam F (f a) (σ t:L) (σ n:L) (σ u) := by
  let Q := u^2-t*u+n
  have na : (u:K)-a≠0 := sub_ne_zero.mpr fun h ↦ outside (h ▸ u.2)
  have nz : (u:K)-((t:K)-a)≠0 := by
    intro h
    apply outside
    have eq : a=(t:K)-(u:K) := by linear_combination h
    rw [eq];exact E.sub_mem t.2 u.2
  have prod : (Q:K)=((u:K)-a)*((u:K)-((t:K)-a)) := by
    dsimp [Q]
    linear_combination relation
  have rewrite : ((u:K)-((t:K)-a))⁻¹=((Q⁻¹:E):K)*((u:K)-a) := by
    rw [Subfield.coe_inv,prod,mul_inv_rev]
    field_simp
  rw [rewrite,scale,map_sub,normalized_scalar E F σ f one scale]
  simp only [map_inv₀,Subfield.coe_inv,mul_inv_rev,inv_inv]
  simp only [inverseParam,Q,map_add,map_sub,map_mul,Subfield.coe_add,Subfield.coe_sub,pow_two,Subfield.coe_mul]
  rw [div_eq_inv_mul]

variable [Fintype F]

theorem field_of_circle_centroid (σ : E ≃+* F) (f : K →+ L) (inj : Function.Injective f) (one : f 1=1)
    (scale : ∀ (u : E) (x : K),f ((u:K)*x)=(σ u:L)*f x) (a : K) (outside : a∉E) (t n : E)
    (relation : a^2=(t:K)*a-(n:K)) (span : ∀ x : K,∃ u v : E,x=(u:K)+(v:K)*a)
    (large : 2<Fintype.card F)
    (center : (∑ z : F,(f (((σ.symm z:K)-((t:K)-a))⁻¹))⁻¹)=0) : ∃ h : K →+* L,∀ x,h x=f x := by
  have out := outside_image E F σ f inj one scale outside
  have sum : (∑ u : F,inverseParam F (f a) (σ t:L) (σ n:L) u)=0 := by
    simpa only [reciprocal_coordinates E F σ f one scale a outside t n relation,RingEquiv.apply_symm_apply] using center
  have eq := centroid_defect F large out (σ t:L) (σ n:L)
  rw [sum,mul_zero] at eq
  exact quadratic_extension E F σ f one scale a t n span relation (by linear_combination -eq)

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.reciprocal_coordinates
#print axioms Erdos722.QuadraticCircleRigidity.field_of_circle_centroid
