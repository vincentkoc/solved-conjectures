import HosoyaNonmonicLocalWitnesses
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Primitive denominators on two linear factors or a quadratic local
lift give rootless examples for prescribed leading coefficients. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre
noncomputable section

private theorem linear_info {a : ℕ} (ha : 0<a) :
    (linear a).natDegree=1 ∧ (linear a).leadingCoeff=a := by
  have nz : (a:ℤ)≠0 := by exact_mod_cast ha.ne'
  have eq : linear a=C (a:ℤ)*X+C (-1:ℤ) := by simp [linear,sub_eq_add_neg]
  rw [eq]
  exact ⟨natDegree_linear nz,leadingCoeff_linear nz⟩

private theorem linear_ne {a : ℕ} (ha : 1<a) (x : ℤ) : (linear a).eval x≠0 := by
  simp only [linear,eval_sub,eval_mul,eval_C,eval_X,eval_one,sub_ne_zero]
  intro eq
  have d : (a:ℤ)∣1 := ⟨x,eq.symm⟩
  have dv : a∣1 := by exact_mod_cast d
  exact (not_le.mpr ha) (Nat.le_of_dvd (by decide) dv)

theorem quadratic_witness {a b : ℕ} (ha : 1<a) (hb : 1<b) (cp : a.Coprime b) :
    (quadratic a b).leadingCoeff=(a*b:ℕ) ∧ (quadratic a b).natDegree=2 ∧
    PrimeIntersective (quadratic a b) ∧ ∀ x : ℤ, (quadratic a b).eval x≠0 := by
  have A := linear_info (a:=a) (by omega)
  have B := linear_info (a:=b) (by omega)
  have anz : linear a≠0 := fun h => by simp [h] at A
  have bnz : linear b≠0 := fun h => by simp [h] at B
  refine ⟨by simp [quadratic,A.2,B.2],by rw [quadratic,natDegree_mul anz bnz,A.1,B.1],
    quadratic_prime_intersective cp,?_⟩
  intro x
  simpa only [quadratic,eval_mul] using mul_ne_zero (linear_ne ha x) (linear_ne hb x)

theorem cubic_witness {a : ℕ} (ha : 1<a) :
    (cubic a).leadingCoeff=a ∧ (cubic a).natDegree=3 ∧
    PrimeIntersective (cubic a) ∧ ∀ x : ℤ, (cubic a).eval x≠0 := by
  have A := linear_info (a:=a) (by omega)
  have anz : linear a≠0 := fun h => by simp [h] at A
  have mon : (unitQuadratic a).Monic := by
    rw [unitQuadratic,sub_eq_add_neg,add_assoc]
    apply monic_X_pow_add
    compute_degree; norm_num
  have deg : (unitQuadratic a).natDegree=2 := by dsimp [unitQuadratic];compute_degree; norm_num
  refine ⟨by simp [cubic,A.2,mon.leadingCoeff],by rw [cubic,natDegree_mul anz mon.ne_zero,A.1,deg],
    cubic_prime_intersective a,?_⟩
  intro x
  rw [cubic,eval_mul]
  apply mul_ne_zero (linear_ne ha x)
  have plus : (0:ℤ)<a := by exact_mod_cast (show 0<a by omega)
  have quad : 0≤x*(x-1) := by
    rcases le_or_gt x 0 with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos hx (by omega)
    · exact mul_nonneg hx.le (by omega)
  change (unitQuadratic a).eval x≠0
  simp only [unitQuadratic,eval_add,eval_sub,eval_pow,eval_X,eval_C]
  nlinarith

theorem coprime_factorization {a : ℕ} (ha : 1<a) (notPower : ¬IsPrimePow a) :
    ∃ u v : ℕ, 1<u ∧ 1<v ∧ u.Coprime v ∧ u*v=a := by
  let p := a.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dvd : p∣a := Nat.minFac_dvd _
  let e := a.factorization p
  have ep : 0<e := Nat.Prime.factorization_pos_of_dvd hp (by omega) dvd
  let v := ordCompl[p] a
  have eq : p^e*v=a := Nat.ordProj_mul_ordCompl_eq_self a p
  have nv : v≠1 := fun h => notPower ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,ep,by simpa [h] using eq⟩)
  have vp : 0<v := Nat.ordCompl_pos _ (by omega)
  exact ⟨p^e,v,Nat.one_lt_pow ep.ne' hp.one_lt,by omega,
    (Nat.coprime_ordCompl hp (by omega : a≠0)).pow_left _,eq⟩

#print axioms quadratic_witness
#print axioms cubic_witness
#print axioms coprime_factorization
end
end Arxiv.«2211.10788».LeadingCoefficient
