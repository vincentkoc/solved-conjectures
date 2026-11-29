import HosoyaHolonomicQuotients

/-! Rational sequences retain the finite-zero obstruction when the
polynomial coefficients lie in any characteristic-zero field. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset Filter Polynomial HosoyaAffineAlgebra Module
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def projectCoeffs (L : K →ₗ[ℚ] ℚ) (P : K[X]) : ℚ[X] :=
  ∑ i∈range (P.natDegree+1),monomial i (L (P.coeff i))

private theorem projection_nonzero (L : K →ₗ[ℚ] ℚ) (P : K[X]) (nonzero : L P.leadingCoeff≠0) :
    projectCoeffs L P≠0 := by
  intro eq
  have h := congrArg (fun Q : ℚ[X] => Q.coeff P.natDegree) eq
  simp [projectCoeffs,coeff_monomial] at h
  exact nonzero h

private theorem eval_project (L : K →ₗ[ℚ] ℚ) (P : K[X]) (t : ℕ) (x : ℚ) :
    L (P.eval (t:K)*(x:K))=(projectCoeffs L P).eval (t:ℚ)*x := by
  have linear (c : K) (q : ℚ) : L (c*(q:K))=L c*q := by
    simpa [Algebra.smul_def,mul_comm] using L.map_smul q c
  rw [linear,eval_eq_sum_range (p:=P)]
  unfold projectCoeffs
  rw [map_sum,Polynomial.eval_finsetSum]
  congr 1
  apply sum_congr rfl
  intro i _
  simpa [eval_monomial] using linear (P.coeff i) ((t:ℚ)^i)

def fieldRelation (f : ℕ→ℚ) (D : ℕ) (P : ℕ→K[X]) (t : ℕ) : Prop :=
  (∑ j∈range D,(P j).eval (t:K)*(f (t+j):K))+(P D).eval (t:K)*(f (t+D):K)=0

theorem rational_shadow (f : ℕ→ℚ) (D : ℕ) (P : ℕ→K[X]) (nz : P D≠0) :
    ∃ R : ℕ→ℚ[X],R D≠0 ∧ ∀ t,fieldRelation f D P t → relation f D R t := by
  obtain ⟨L,nonzero⟩ := Projective.exists_dual_ne_zero ℚ (leadingCoeff_ne_zero.mpr nz)
  refine ⟨fun j => projectCoeffs L (P j),projection_nonzero _ _ nonzero,?_⟩
  intro t h
  unfold fieldRelation at h
  have eq := congrArg L h
  simpa only [relation,map_add,map_sum,map_zero,eval_project] using eq

theorem field_relation_zeros (A B : List AffineSite) (nonempty : B≠[]) (reduced : ∀ u∈B,u∉A)
    (stepsA : ∀ u∈A,0<u.step) (stepsB : ∀ u∈B,0<u.step) (D : ℕ) (P : ℕ→K[X]) (nz : P D≠0) :
    {t : ℕ | fieldRelation (quotient A B) D P t}.Finite := by
  obtain ⟨R,r,sub⟩ := rational_shadow (quotient A B) D P nz
  exact (finite_relation_zeros A B nonempty reduced stepsA stepsB D R r).subset (fun t h => sub t h)

theorem canonical_field_reciprocal_zeros (D : ℕ) (P : ℕ→K[X]) (nz : P D≠0) :
    {t : ℕ | fieldRelation (fun n => (lucasFibonacciSum n:ℚ)⁻¹) D P t}.Finite := by
  obtain ⟨R,r,sub⟩ := rational_shadow (fun n => (lucasFibonacciSum n:ℚ)⁻¹) D P nz
  exact (canonical_reciprocal_relation_zeros D R r).subset (fun t h => sub t h)

theorem field_recurrence_iff (A B : List AffineSite) (reduced : ∀ u∈B,u∉A)
    (stepsA : ∀ u∈A,0<u.step) (stepsB : ∀ u∈B,0<u.step) :
    (∃ D : ℕ,∃ P : ℕ→K[X],P D≠0 ∧ ∀ᶠ t : ℕ in atTop,fieldRelation (quotient A B) D P t) ↔ B=[] := by
  constructor
  · rintro ⟨D,P,nz,ev⟩
    obtain ⟨R,r,sub⟩ := rational_shadow (quotient A B) D P nz
    exact (quotient_pRecursive_iff A B reduced stepsA stepsB).mp ⟨D,R,r,ev.mono sub⟩
  · rintro rfl
    obtain ⟨D,c,top,ok⟩ := integer_recurrence A
    refine ⟨D,fun j => C (c j:K),C_ne_zero.mpr (by exact_mod_cast top),Eventually.of_forall ?_⟩
    intro t
    have q : quotient A [] = fun n => (values A n:ℚ) := by
      funext n;unfold quotient;rw [show values [] n=1 by rfl];simp
    rw [q]
    simp only [fieldRelation,eval_C,Rat.cast_natCast]
    exact_mod_cast ok t

#print axioms field_recurrence_iff
#print axioms field_relation_zeros
#print axioms canonical_field_reciprocal_zeros
end
end Arxiv.«2211.10788».HosoyaQuotients
