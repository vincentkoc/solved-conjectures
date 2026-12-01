import Mathlib

/-! The shifted discriminant numerators have distinct simple zeros and square leading
coefficient on every even set of shifts. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Finset
noncomputable section

def scale (a : ℕ) : ℚ := 8*(4:ℚ)^a
def branch (a : ℕ) : ℚ[X] := C (scale a)*X + C 5
def numerator (A : Finset ℕ) : ℚ[X] := ∏ a ∈ A, branch a

theorem scale_pos (a : ℕ) : 0 < scale a := by unfold scale;positivity

theorem scale_injective : Function.Injective scale := by
  intro a b eq
  have pow : (4:ℚ)^a=4^b := by unfold scale at eq;linarith
  exact (pow_right_injective₀ (by norm_num : (0:ℚ)<4) (by norm_num : (4:ℚ)≠1)) pow

theorem degree_branch (a : ℕ) : (branch a).natDegree=1 := by
  rw [branch,natDegree_add_C,natDegree_C_mul (scale_pos a).ne',natDegree_X]

theorem branch_ne (a : ℕ) : branch a≠0 := by intro z;have h := degree_branch a;simp [z] at h

theorem lead_branch (a : ℕ) : (branch a).leadingCoeff=scale a := by
  rw [branch,leadingCoeff_add_of_degree_lt' (degree_lt_degree (by
    rw [natDegree_C,natDegree_C_mul (scale_pos a).ne',natDegree_X];decide)),leadingCoeff_mul_X,leadingCoeff_C]

theorem degree_numerator (A : Finset ℕ) : (numerator A).natDegree=A.card := by
  rw [numerator,natDegree_prod _ _ (fun a _ => branch_ne a)]
  simp [degree_branch]

theorem lead_even {A : Finset ℕ} {m : ℕ} (card : A.card=2*m) :
    (numerator A).leadingCoeff=((8:ℚ)^m * ∏ a ∈ A,(2:ℚ)^a)^2 := by
  rw [numerator,leadingCoeff_prod]
  simp only [lead_branch,scale,Finset.prod_mul_distrib,Finset.prod_const,card]
  have each (a : ℕ) : (4:ℚ)^a=((2:ℚ)^a)^2 := by rw [←pow_mul,pow_mul'];norm_num
  simp only [each,mul_pow,Finset.prod_pow,show 2*m=m*2 by omega,pow_mul]

theorem at_branch (a b : ℕ) : (branch b).eval (-(5/scale a))=0 ↔ b=a := by
  simp only [branch,eval_add,eval_mul,eval_C,eval_X]
  constructor
  · intro eq
    apply scale_injective
    field_simp [(scale_pos a).ne'] at eq
    linarith
  · rintro rfl
    field_simp [(scale_pos b).ne']
    norm_num

theorem numerator_ne_square {A : Finset ℕ} (ne : A.Nonempty) (q : ℚ[X]) :
    numerator A ≠ q^2 := by
  obtain ⟨a,mem⟩ := ne
  let x := -(5/scale a)
  let g := numerator (A.erase a)
  have tail : g.eval x ≠ 0 := by
    rw [show g=numerator (A.erase a) from rfl,numerator,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b hb => (at_branch a b).not.mpr (ne_of_mem_erase hb)
  have zero : (branch a).eval x=0 := (at_branch a a).mpr rfl
  have split : numerator A=branch a*g := (Finset.mul_prod_erase A branch mem).symm
  intro eq
  have hq : q.eval x=0 := by
    have h := congrArg (Polynomial.eval x) eq
    rw [split,eval_mul,zero,zero_mul,eval_pow] at h
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp h.symm
  have d := congrArg (fun f : ℚ[X] => f.derivative.eval x) eq
  change (numerator A).derivative.eval x=(q^2).derivative.eval x at d
  rw [split,derivative_mul,eval_add,eval_mul,eval_mul,zero,zero_mul,add_zero,derivative_pow] at d
  have der : (branch a).derivative = C (scale a) := by simp [branch]
  simp [der,hq] at d
  exact d.elim (scale_pos a).ne' tail

#print axioms numerator_ne_square
#print axioms lead_even
end
end CunninghamChain.JonesQuadraticShifts
