import Erdos722CentroidOfCircleSamples
import Erdos722ReciprocalCircleCoordinates

/-! The accepted image of a circle gives a zero centroid after
reciprocating at the prescribed incident point in both fields. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L] [DecidableEq L] [Fintype L] (E : Subfield K)
    (F : Subfield L) [Fintype F]

theorem accepted_centroid (σ : E ≃+* F) (large : 2<Fintype.card F)
    (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x))
    (A : Finset (OnePoint K)) (off : ∞∉A) (accepted : A.map u∈design F)
    (c s z : K) (hc : (↑c : OnePoint K)∈A) (sn : s≠0) (out : z∉E)
    (param : ∀ v : E,(↑(c+s*((v:K)-z)⁻¹) : OnePoint K)∈A)
    (g : K →+ L) (ginj : Function.Injective g) (D : L) (dn : D≠0)
    (repr : ∀ x : K,f (c+s*x)=f c+D*g x) : ∑ v : F,(g (((σ.symm v:K)-z)⁻¹))⁻¹=0 := by
  have finite : ∞∉A.map u := fun h ↦ off ((mem_map' u).mp (hi.symm ▸ h))
  have inc := (hf c) ▸ (mem_map' u).mpr hc
  obtain ⟨d,e,_,_,line⟩ := reciprocal_axis F (A.map u) accepted finite (f c) inc
  refine zero_of_line_samples F large _ ?_ (D*d) (D*e) ?_
  · intro x y eq
    apply σ.symm.injective
    apply Subtype.ext
    exact sub_left_inj.mp (inv_inj.mp (ginj (inv_inj.mp eq)))
  intro v
  let x := (((σ.symm v:K)-z)⁻¹)
  have nz : x≠0 := inv_ne_zero (sub_ne_zero.mpr fun h ↦ out (h ▸ (σ.symm v).2))
  have different : c+s*x≠c := by simpa only [ne_eq,add_eq_left,mul_eq_zero,not_or] using And.intro sn nz
  have hit := (hf (c+s*x)) ▸ (mem_map' u).mpr (param (σ.symm v))
  obtain ⟨b,hb⟩ := (line _ (f.injective.ne different)).mp hit
  rw [repr,add_sub_cancel_left,mul_inv_rev] at hb
  refine ⟨b,?_⟩
  change (g x)⁻¹=D*d+(b:L)*(D*e)
  calc
    (g x)⁻¹ = D*((g x)⁻¹*D⁻¹) := by field_simp
    _ = _ := by rw [hb];ring

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.accepted_centroid
