import Erdos722QuadraticScalarExtension

/-! Recenter a semiaffine injection at any origin and normalize its
value on any nonzero step. Both operations preserve scalar-linearity. -/
namespace Erdos722.QuadraticCircleRigidity
variable {K L : Type*} [Field K] [Field L] (E : Subfield K) (F : Subfield L)

theorem normalize_at_step (σ : E ≃+* F) (f : K ↪ L)
    (cov : ∀ (a : E) (b : K),∃ d : L,∀ x : K,f ((a:K)*x+b)=(σ a:L)*f x+d)
    (c s : K) (step : s≠0) :
    ∃ (g : K →+ L) (D : L),D≠0 ∧ Function.Injective g ∧ g 1=1 ∧
      (∀ (a : E) (x : K),g ((a:K)*x)=(σ a:L)*g x) ∧ ∀ x : K,f (c+s*x)=f c+D*g x := by
  have translate (x b : K) : f (x+b)=f x+f b-f 0 := by
    obtain ⟨d,hd⟩ := cov 1 b
    have atx := hd x
    have at0 := hd 0
    simp only [Subfield.coe_one,map_one,one_mul,zero_add] at atx at0
    linear_combination atx-at0
  have scale (a : E) (x : K) : f ((a:K)*x)-f 0=(σ a:L)*(f x-f 0) := by
    obtain ⟨d,hd⟩ := cov a 0
    have atx := hd x
    have at0 := hd 0
    simp only [mul_zero,add_zero] at atx at0
    linear_combination atx-at0
  let D := f s-f 0
  have dn : D≠0 := sub_ne_zero.mpr (f.injective.ne step)
  let g : K →+ L := {
    toFun := fun x ↦ (f (s*x)-f 0)/D
    map_zero' := by simp
    map_add' := fun x y ↦ by rw [mul_add,translate];ring }
  refine ⟨g,D,dn,?_,?_,?_,?_⟩
  · intro x y eq
    change (f (s*x)-f 0)/D=(f (s*y)-f 0)/D at eq
    exact mul_left_cancel₀ step (f.injective (sub_left_inj.mp ((div_left_inj' dn).mp eq)))
  · change (f (s*1)-f 0)/D=1
    rw [mul_one]
    exact div_self dn
  · intro a x
    change (f (s*((a:K)*x))-f 0)/D=(σ a:L)*((f (s*x)-f 0)/D)
    rw [mul_left_comm s (a:K),scale]
    ring
  intro x
  change f (c+s*x)=f c+D*((f (s*x)-f 0)/D)
  rw [translate]
  field_simp
  ring

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.normalize_at_step
