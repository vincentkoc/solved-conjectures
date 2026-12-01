import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic

/-! A scalar-semilinear injection on a quadratic plane is a field
embedding as soon as one generating coordinate satisfies its equation. -/
namespace Erdos722.QuadraticCircleRigidity
variable {K L : Type*} [Field K] [Field L] (E : Subfield K) (F : Subfield L)

theorem normalized_scalar (σ : E ≃+* F) (f : K →+ L) (one : f 1=1)
    (scale : ∀ (u : E) (x : K),f ((u:K)*x)=(σ u:L)*f x) (u : E) : f (u:K)=(σ u:L) := by
  simpa only [mul_one,one] using scale u 1

theorem quadratic_extension (σ : E ≃+* F) (f : K →+ L) (one : f 1=1)
    (scale : ∀ (u : E) (x : K),f ((u:K)*x)=(σ u:L)*f x) (a : K) (t n : E)
    (span : ∀ x : K,∃ u v : E,x=(u:K)+(v:K)*a) (relation : a^2=(t:K)*a-(n:K))
    (image : (f a)^2=(σ t:L)*f a-(σ n:L)) : ∃ h : K →+* L,∀ x,h x=f x := by
  have coord (u v : E) : f ((u:K)+(v:K)*a)=(σ u:L)+(σ v:L)*f a := by
    rw [map_add,normalized_scalar E F σ f one scale,scale]
  have mul (x y : K) : f (x*y)=f x*f y := by
    obtain ⟨i,j,rfl⟩ := span x
    obtain ⟨k,l,rfl⟩ := span y
    have eq : ((i:K)+(j:K)*a)*((k:K)+(l:K)*a)=
        ((i*k-j*l*n:E):K)+((i*l+j*k+j*l*t:E):K)*a := by
      push_cast
      linear_combination (j:K)*(l:K)*relation
    rw [eq,coord,coord,coord]
    simp only [map_add,map_sub,map_mul,Subfield.coe_add,Subfield.coe_sub,Subfield.coe_mul]
    linear_combination -(σ j:L)*(σ l:L)*image
  exact ⟨{toFun:=f,map_one':=one,map_zero':=f.map_zero,map_add':=f.map_add,map_mul':=mul},fun _ ↦ rfl⟩

theorem outside_image (σ : E ≃+* F) (f : K →+ L) (inj : Function.Injective f)
    (one : f 1=1) (scale : ∀ (u : E) (x : K),f ((u:K)*x)=(σ u:L)*f x)
    {a : K} (outside : a∉E) : f a∉F := by
  intro hit
  obtain ⟨u,hu⟩ := σ.surjective ⟨f a,hit⟩
  have eq : f (u:K)=f a := (normalized_scalar E F σ f one scale u).trans (congrArg Subtype.val hu)
  exact outside (inj eq ▸ u.2)

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.normalized_scalar
#print axioms Erdos722.QuadraticCircleRigidity.quadratic_extension
#print axioms Erdos722.QuadraticCircleRigidity.outside_image
