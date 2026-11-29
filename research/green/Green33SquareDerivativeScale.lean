import Green33SquareRootDerivatives

/-! The critical derivative of the square root of an odd-degree polynomial. -/
namespace Green33PolynomialCurvature
open Polynomial Filter
open scoped Topology

/-- In degree 2m+1 the (m+1)-st derivative has size comparable to 1/√x.
The normalized square tends to an explicit positive real number. -/
theorem critical_scale (A:ℝ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m+1) (lc:0<A.leadingCoeff) :
    ∃ c:ℝ,0<c ∧ Tendsto (fun x:ℝ=>x*(sqrtDerivative A (m+1) x)^2) atTop (𝓝 c) := by
  let B:=numerator A (m+1)
  obtain ⟨bd,bl⟩:=numerator_degree A m mp deg lc (m+1) le_rfl
  change B.natDegree=2*m*(m+1) at bd
  change 0<B.leadingCoeff at bl
  let P:ℝ[X]:=X*B^2
  let Q:ℝ[X]:=A^(2*m+1)
  have az:A≠0:=leadingCoeff_ne_zero.mp lc.ne'
  have bz:B≠0:=leadingCoeff_ne_zero.mp bl.ne'
  have pn:P≠0:=mul_ne_zero X_ne_zero (pow_ne_zero _ bz)
  have qn:Q≠0:=pow_ne_zero _ az
  have degrees:P.degree=Q.degree:=by
    rw [degree_eq_natDegree pn,degree_eq_natDegree qn];congr 1
    dsimp [P,Q];rw [natDegree_mul X_ne_zero (pow_ne_zero _ bz),natDegree_X,natDegree_pow,natDegree_pow,bd,deg];ring
  have pl:0<P.leadingCoeff:=by simp [P];positivity
  have ql:0<Q.leadingCoeff:=by simp [Q];positivity
  refine ⟨P.leadingCoeff/Q.leadingCoeff,div_pos pl ql,?_⟩
  apply (div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Q degrees).congr'
  have pos:= (A.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (by omega)) lc.le).eventually_gt_atTop 0
  filter_upwards [pos] with x hp
  have power:((A.eval x)^(1/2-((m+1:ℕ):ℝ)))^2=((A.eval x)^(2*m+1))⁻¹:=by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hp.le]
    rw [show (1/2-((m+1:ℕ):ℝ))*(2:ℕ)=-((2*m+1:ℕ):ℝ) by push_cast;ring,Real.rpow_neg hp.le,Real.rpow_natCast]
  simp only [P,Q,eval_mul,eval_X,eval_pow,sqrtDerivative,mul_pow,power]
  change x*(B.eval x)^2/(A.eval x)^(2*m+1)=_
  ring

#print axioms critical_scale
end Green33PolynomialCurvature
