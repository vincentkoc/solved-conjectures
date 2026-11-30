import CunninghamJonesQuarticExtensionTest
import CunninghamJonesQuarticQuadraticField

/-! A primitive element for the exceptional reducible shift comes from the two quadratic factors. -/
namespace CunninghamChain.QuarticGalois
open Polynomial Module
noncomputable section

def primitivePolynomial : ℚ[X] := X^4+C 18*X^2+C 25

theorem primitive_irreducible : Irreducible primitivePolynomial := by
  apply irreducible_quartic_test (by unfold primitivePolynomial; monicity!)
    (by unfold primitivePolynomial;compute_degree!)
  · intro x
    simp only [primitivePolynomial,eval_add,eval_pow,eval_X,eval_mul,eval_C]
    positivity
  intro a b c e h
  have pol : X^4+C (a+c)*X^3+C (b+a*c+e)*X^2+C (a*e+b*c)*X+C (b*e)=primitivePolynomial := by
    rw [←h];simp only [map_add,map_mul];ring
  have h₃ := congrArg (fun f : ℚ[X] => f.coeff 3) pol
  have h₂ := congrArg (fun f : ℚ[X] => f.coeff 2) pol
  have h₁ := congrArg (fun f : ℚ[X] => f.coeff 1) pol
  have h₀ := congrArg (fun f : ℚ[X] => f.coeff 0) pol
  simp only [primitivePolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₃ h₂ h₁ h₀
  norm_num at h₃ h₂ h₁ h₀
  have hc : c= -a := by linarith
  subst c
  have prod : a*(e-b)=0 := by linear_combination h₁
  rcases mul_eq_zero.mp prod with r|r
  · subst a
    have ns : ¬IsSquare (224:ℚ) := by norm_num
    apply ns;refine ⟨b-e,?_⟩
    have sum : b+e=18 := by linarith
    nlinarith [congrArg (fun z:ℚ => z^2) sum]
  · have eb : e=b := sub_eq_zero.mp r
    subst e
    have h : (b-5)*(b+5)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> nlinarith [sq_nonneg a]

def leftFactor : ℚ[X] := X^2+C 3*X+C 4
def rightFactor : ℚ[X] := X^2-C 2*X+C 3

theorem twelve_factors : quartic (12:ℚ)=leftFactor*rightFactor := by
  unfold quartic leftFactor rightFactor;simp only [_root_.map_ofNat];ring

private theorem left_radical {K : Type*} [Field K] [Algebra ℚ K] (a : K)
    (h : (leftFactor.map (algebraMap ℚ K)).eval a=0) : (2*a+3)^2= -7 := by
  rw [eval_map_algebraMap] at h
  simp [leftFactor] at h
  linear_combination 4*h

private theorem right_radical {K : Type*} [Field K] [Algebra ℚ K] (b : K)
    (h : (rightFactor.map (algebraMap ℚ K)).eval b=0) : (b-1)^2= -2 := by
  rw [eval_map_algebraMap] at h
  simp [rightFactor] at h
  linear_combination h

theorem exceptional_degree_dvd : 4 ∣ finrank ℚ (leftFactor*rightFactor).SplittingField := by
  let E := (leftFactor*rightFactor).SplittingField
  have hl : leftFactor.natDegree=2 := by unfold leftFactor;compute_degree!
  have hr : rightFactor.natDegree=2 := by unfold rightFactor;compute_degree!
  have split := SplittingField.splits (leftFactor*rightFactor)
  rw [Polynomial.map_mul,splits_mul (map_ne_zero (ne_zero_of_natDegree_gt (by omega : 0<leftFactor.natDegree)))
    (map_ne_zero (ne_zero_of_natDegree_gt (by omega : 0<rightFactor.natDegree)))] at split
  obtain ⟨a,ha⟩ := split.1.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [natDegree_map,hl];decide))
  obtain ⟨b,hb⟩ := split.2.exists_eval_eq_zero (degree_ne_of_natDegree_ne (by rw [natDegree_map,hr];decide))
  let u : E := 2*a+3
  let v : E := b-1
  have hu : u^2= -7 := left_radical a ha
  have hv : v^2= -2 := right_radical b hb
  have hz : aeval (u+v) primitivePolynomial=0 := by
    simp only [primitivePolynomial,map_add,map_pow,aeval_X,map_mul,_root_.map_ofNat]
    linear_combination (u^2+4*u*v+6*v^2+11)*hu + (v^2+4*u*v-26)*hv
  have dvd := degree_dvd_of_root primitive_irreducible (by unfold primitivePolynomial;monicity!) hz
  rwa [show primitivePolynomial.natDegree=4 by unfold primitivePolynomial;compute_degree!] at dvd

#print axioms primitive_irreducible
#print axioms exceptional_degree_dvd
end
end CunninghamChain.QuarticGalois
