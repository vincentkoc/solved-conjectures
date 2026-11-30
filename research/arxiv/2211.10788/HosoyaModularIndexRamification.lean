import HosoyaCompositeFactorSpectrum
import HosoyaModularIndexMultiplicity

/-! Conjugate polynomial identity and exact geometric root multiplicities for the upper index form. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial
noncomputable section

theorem affine_difference {K : Type*} [Field K] [Infinite K] {a b : K}
    (ha : a^2=a+1) (hb : b^2=b+1) (r d : ℕ) :
    C (a-b)*((upperIndexPolynomial r d).map (Int.castRingHom K)) =
      difference a b ((3+a)*a^r) ((3+b)*b^r) d := by
  apply Polynomial.funext
  intro x
  have val : ((upperIndexPolynomial r d).map (Int.castRingHom K)).eval x=upperIndexForm x 1 d r := by
    simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id] using
      upperIndexPolynomial_aeval (F:=K) r d x
  simpa only [difference,eval_mul,eval_C,val,eval_sub,eval_add,eval_X,eval_pow,mul_one]
    using (show _ from upper_form_conjugates ha hb x 1 r d)

theorem upper_geometric_multiplicity {p : ℕ} [Fact p.Prime]
    (hp5 : p≠5) (hp11 : p≠11) {h e : ℕ} (hc : ¬p∣e) (r : ℕ)
    {z : AlgebraicClosure (ZMod p)}
    (root : ((upperIndexPolynomial r (e*p^h)).map (Int.castRingHom _)).IsRoot z) :
    ((upperIndexPolynomial r (e*p^h)).map (Int.castRingHom _)).rootMultiplicity z=p^h := by
  let K := AlgebraicClosure (ZMod p)
  have h5 : (5:K)≠0 := by
    exact (CharP.cast_eq_zero_iff K p 5).not.mpr (fun dv => hp5 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  have h11 : (11:K)≠0 := by
    exact (CharP.cast_eq_zero_iff K p 11).not.mpr (fun dv => hp11 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  obtain ⟨a,b,ha,hb,_,ab,au,bu⟩ := upperIndexForm_conjugate_data K h5 h11 r
  let F := (upperIndexPolynomial r (e*p^h)).map (Int.castRingHom K)
  let D := difference a b ((3+a)*a^r) ((3+b)*b^r) (e*p^h)
  have eqn : C (a-b)*F=D := affine_difference ha hb r _
  have dr : D.IsRoot z := by rw [←eqn,IsRoot,eval_mul,root.eq_zero,mul_zero]
  have hp := (Fact.out : p.Prime).pos
  have pos : 0<e := Nat.pos_of_ne_zero fun he => hc (he ▸ dvd_zero _)
  have dn : D≠0 := difference_ne_zero ab au (by positivity)
  have mult : D.rootMultiplicity z=p^h := inseparable_difference_root ab au bu hc dr
  rw [←eqn,rootMultiplicity_mul (by rwa [eqn]),rootMultiplicity_C,zero_add] at mult
  exact mult

#print axioms affine_difference
#print axioms upper_geometric_multiplicity
end
end Arxiv.«2211.10788».IndexFactorCensus
