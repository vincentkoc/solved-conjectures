import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Polynomial numerators for the derivatives of a square root. -/
namespace Green33PolynomialCurvature
open Polynomial Filter
open scoped Topology

/-- The j-th derivative of sqrt A on the positive locus is Bⱼ A^(1/2−j). -/
noncomputable def numerator (A:ℝ[X]) : ℕ→ℝ[X]
  | 0=>1
  | j+1=>(numerator A j).derivative*A+C (1/2-(j:ℝ))*(numerator A j*A.derivative)

noncomputable def sqrtDerivative (A:ℝ[X]) (j:ℕ) (x:ℝ):ℝ:=
  (numerator A j).eval x*(A.eval x)^(1/2-(j:ℝ))

theorem sqrtDerivative_zero (A:ℝ[X]) (x:ℝ) : sqrtDerivative A 0 x=Real.sqrt (A.eval x) := by
  simp [sqrtDerivative,numerator,Real.sqrt_eq_rpow]

theorem sqrtDerivative_step (A:ℝ[X]) (j:ℕ) (x:ℝ) (pos:0<A.eval x) :
    HasDerivAt (sqrtDerivative A j) (sqrtDerivative A (j+1) x) x := by
  have hd:=((numerator A j).hasDerivAt x).mul ((A.hasDerivAt x).rpow_const (p:=1/2-(j:ℝ)) (Or.inl pos.ne'))
  apply hd.congr_deriv
  symm
  change (numerator A (j+1)).eval x*(A.eval x)^(1/2-((j+1:ℕ):ℝ))=_
  simp only [numerator,eval_add,eval_mul,eval_C,Nat.cast_add_one]
  have id:(A.eval x)^(1/2-(j:ℝ))=(A.eval x)^(1/2-(j:ℝ)-1)*A.eval x:=by
    rw [←Real.rpow_add_one pos.ne'];congr 1;ring
  rw [id,show (1/2-(j+1):ℝ)=1/2-j-1 by ring]
  ring

/-- Up to the first derivative of negative homogeneity in odd degree,
the numerator has its expected degree and positive leading coefficient. -/
theorem numerator_degree (A:ℝ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m+1) (lc:0<A.leadingCoeff)
    (j:ℕ) (cap:j≤m+1) :
    (numerator A j).natDegree=2*m*j ∧ 0<(numerator A j).leadingCoeff := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    obtain ⟨bd,bl⟩:=ih (by omega)
    let B:=numerator A j
    change B.natDegree=2*m*j at bd
    change 0<B.leadingCoeff at bl
    have ad:A.derivative.natDegree=2*m:=by rw [natDegree_derivative,deg];omega
    have al:A.derivative.leadingCoeff=A.leadingCoeff*(2*m+1):=by simp [deg]
    rcases Nat.eq_zero_or_pos j with eq|jp
    · subst j
      have first:numerator A (0+1)=C (1/2)*A.derivative:=by simp [numerator]
      rw [first,natDegree_C_mul (by norm_num : (1/2:ℝ)≠0),ad,leadingCoeff_mul,leadingCoeff_C,al]
      constructor
      · simp
      · positivity
    let d:=2*m*(j+1)
    have positive:0<B.natDegree:=by rw [bd];positivity
    have left:B.derivative.natDegree+A.natDegree=d:=by rw [natDegree_derivative,deg,bd];dsimp [d];nlinarith [Nat.sub_add_cancel (by omega : 1≤2*m*j)]
    have right:B.natDegree+A.derivative.natDegree=d:=by rw [bd,ad];dsimp [d];ring
    have top:(numerator A (j+1)).coeff d=B.leadingCoeff*A.leadingCoeff*((m:ℝ)+1/2-j):=by
      change (B.derivative*A+C (1/2-(j:ℝ))*(B*A.derivative)).coeff d=_
      rw [coeff_add,coeff_C_mul,←left,coeff_mul_degree_add_degree,left,←right,coeff_mul_degree_add_degree,leadingCoeff_derivative,al,bd]
      push_cast;ring
    have tj:(j:ℝ)≤m:=by exact_mod_cast (show j≤m by omega)
    have tp:0<(numerator A (j+1)).coeff d:=by
      rw [top];apply mul_pos (mul_pos bl lc);linarith only [tj]
    have bound:(numerator A (j+1)).natDegree≤d:=by
      apply natDegree_add_le_of_degree_le (natDegree_mul_le.trans left.le)
      exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans right.le)
    have degB:=natDegree_eq_of_le_of_coeff_ne_zero bound tp.ne'
    exact ⟨degB,by simpa only [leadingCoeff,degB] using tp⟩

#print axioms sqrtDerivative_step
#print axioms numerator_degree
end Green33PolynomialCurvature
