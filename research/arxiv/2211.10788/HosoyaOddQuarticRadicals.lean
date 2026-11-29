import HosoyaOddQuadraticForms
import HosoyaQuarticCoordinates

/-! Compatible quartic radicals in a field containing the degree-four and odd Dickson layers. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial Erdos478.FrobeniusCounts DicksonModels QuarticTests
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

omit [Algebra ℚ K] in
theorem model_four (b : Bool) :
    model K 4 b=form K (if b then .targetQuartic else .sourceQuartic) := by
  cases b <;>
    norm_num [model,form,biquadratic,dickson_add_two,dickson_zero,dickson_one,
      show (4:ℕ)=2+2 from rfl,show (3:ℕ)=1+2 from rfl,show (2:ℕ)=0+2 from rfl,
      Polynomial.C_ofNat] <;> ring

omit [Algebra ℚ K] in
private theorem split_factor_root (t : Test) (d : K) (other : K[X])
    (sp : (form K t).Splits) (eq : form K t=quadratic d*other) : ∃ x : K, x^2=d := by
  have factor := sp.of_dvd (form_monic K t).ne_zero (show quadratic d ∣ form K t from ⟨other,eq⟩)
  have degree : (quadratic d).natDegree=2 := by unfold quadratic; compute_degree!
  obtain ⟨x,hx⟩ := factor.exists_eval_eq_zero (degree_ne_of_natDegree_ne (degree.trans_ne (by decide : 2≠0)))
  exact ⟨x,(quadratic_root _ _).mp hx⟩

variable {n : ℕ} [NeZero n] (Z : Layer K (4*n)) (h11 : 11∣n)

theorem compatible_radicals :
    let L := Z.atDivisor (r:=4) rfl
    ∃ r : Radicals K, r.i=imaginary Z ∧ r.u=L.disc ∧ r.v=elevenRoot L (imaginary Z) h11 := by
  let L := Z.atDivisor (r:=4) rfl
  let T : Layer K 4 := Z.atDivisor (r:=n) (Nat.mul_comm n 4)
  let i := imaginary Z
  let u := L.disc
  let v := elevenRoot L i h11
  have hi : i^2= -1 := imaginary_sq Z
  have hu : u^2=5 := L.disc_sq
  have hv : v^2=11 := elevenRoot_sq L i hi h11
  have s := T.model_splits false
  have t := T.model_splits true
  rw [model_four] at s t
  obtain ⟨a,ha⟩ := split_factor_root _ _ _ s (source_factors i hi)
  obtain ⟨b,hb⟩ := split_factor_root _ _ _ t (target_factors v hv)
  exact ⟨⟨i,u,v,a,b,hi,hu,hv,ha,hb⟩,rfl,rfl,rfl⟩

#print axioms compatible_radicals
end
end Arxiv.«2211.10788».OddHosoyaAction
