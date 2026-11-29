import Green33RationalModelLimit
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.Basic

/-! The square root of an even-degree natural polynomial agrees up to
vanishing additive error with a rational polynomial times a squarefree root. -/
namespace Green33PolynomialRigidity
open Polynomial Filter
open scoped Topology

theorem even_polynomial_model (A:ℕ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m) :
    ∃ d:ℕ,0<d ∧ Squarefree d ∧ ∃ b:ℕ,b^2*d=A.leadingCoeff ∧
      ∃ F:ℚ[X],F.natDegree=m ∧
        Tendsto (fun n:ℕ=>(Real.sqrt (A.eval n:ℕ):ℂ)-(Real.sqrt (d:ℝ):ℂ)*((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0) := by
  let ψ:=Nat.castRingHom ℚ
  let φ:=Rat.castHom ℝ
  let Q:=A.map ψ
  have qd:Q.natDegree=2*m:=(natDegree_map_eq_of_injective (by exact Nat.cast_injective) _).trans deg
  have ql:Q.leadingCoeff=(A.leadingCoeff:ℚ):=leadingCoeff_map_of_injective (by exact Nat.cast_injective) _
  have pos:0<A.leadingCoeff:=Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr (by intro z;rw [z,natDegree_zero] at deg;omega))
  obtain ⟨d,b,dp,bp,fac,sf⟩:=Nat.sq_mul_squarefree_of_pos pos
  obtain ⟨B,mon,bd,rem⟩:=square_model Q m mp qd
  let F:=C (b:ℚ)*B
  refine ⟨d,dp,sf,b,fac,F,(natDegree_C_mul (by exact_mod_cast bp.ne' : (b:ℚ)≠0)).trans bd,?_⟩
  have inj:Function.Injective φ:=Rat.cast_injective
  have bl:(B.map φ).leadingCoeff=1:=(mon.map φ).leadingCoeff
  have degB:(B.map φ).natDegree=m:=(natDegree_map_eq_of_injective inj _).trans bd
  have err:((Q-C Q.leadingCoeff*B^2).map φ).natDegree<(B.map φ).natDegree:=by
    rwa [natDegree_map_eq_of_injective inj _,degB]
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_C] at err
  have top:φ Q.leadingCoeff=(A.leadingCoeff:ℝ):=by rw [ql];simp [φ]
  rw [top] at err
  have real:=root_model_limit (Q.map φ) (B.map φ) _ (by exact_mod_cast pos) (by rw [bl];norm_num) (degB ▸ mp) err
  have lim:=real.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have evQ (n:ℕ):(Q.map φ).eval (n:ℝ)=(A.eval n:ℕ):=by
    change (Q.map φ).eval (φ (ψ n))=φ (ψ (A.eval n))
    rw [eval_map_apply];dsimp only [Q];rw [eval_map_apply]
  have evB (n:ℕ):(B.map φ).eval (n:ℝ)=((B.eval (n:ℚ):ℚ):ℝ):=by
    change (B.map φ).eval (φ (n:ℚ))=φ (B.eval (n:ℚ))
    rw [eval_map_apply]
  have root:Real.sqrt (A.leadingCoeff:ℝ)=(b:ℝ)*Real.sqrt d:=by
    rw [←fac,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  have rlim:Tendsto (fun n:ℕ=>Real.sqrt (A.eval n:ℕ)-Real.sqrt d*((F.eval (n:ℚ):ℚ):ℝ)) atTop (𝓝 0):=by
    convert lim using 1
    funext n
    simp only [Function.comp_apply,evQ,evB,root,F,eval_mul,eval_C,Rat.cast_mul,Rat.cast_natCast];ring
  simpa only [Complex.ofReal_zero,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ratCast] using
    (tendsto_ofReal_iff.mpr rlim)

#print axioms even_polynomial_model
end Green33PolynomialRigidity
