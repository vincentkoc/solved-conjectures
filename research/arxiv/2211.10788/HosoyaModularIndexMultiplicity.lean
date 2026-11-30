import Mathlib

/-! Multiplicity of the roots of a difference of powers of two distinct linear forms. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial
noncomputable section

def difference {K : Type*} [Field K] (a b A B : K) (d : ℕ) : K[X] :=
  C A*(X+C a)^d-C B*(X+C b)^d

theorem difference_ne_zero {K : Type*} [Field K] {a b A B : K} (ab : a≠b) (au : A≠0)
    {d : ℕ} (pos : 0<d) : difference a b A B d≠0 := by
  intro h
  have e := congrArg (Polynomial.eval (-b)) h
  have nz : -b+a≠0 := by intro v;apply ab;linear_combination v
  simp [difference,zero_pow pos.ne',au,nz] at e

theorem simple_difference_root {K : Type*} [Field K] {a b A B z : K} (ab : a≠b)
    (au : A≠0) (bu : B≠0) {d : ℕ} (dc : (d:K)≠0) (root : (difference a b A B d).IsRoot z) :
    (difference a b A B d).rootMultiplicity z=1 := by
  obtain (_|k) := d
  · simp at dc
  let F := difference a b A B (k+1)
  have nz : F≠0 := difference_ne_zero ab au (Nat.zero_lt_succ _)
  have zero : A*(z+a)^(k+1)=B*(z+b)^(k+1) := by
    simpa [IsRoot,difference,sub_eq_zero] using root
  have za : z+a≠0 := by
    intro vz
    have zb : z+b≠0 := fun vs => ab (add_left_cancel (vz.trans vs.symm))
    exact mul_ne_zero bu (pow_ne_zero (k+1) zb) (by simpa [vz] using zero.symm)
  have positive : 0<F.rootMultiplicity z := (rootMultiplicity_pos nz).mpr root
  have upper : ¬1<F.rootMultiplicity z := by
    intro hi
    have der := ((one_lt_rootMultiplicity_iff_isRoot nz).mp hi).2
    have e : (k+1:K)*(A*(z+a)^k-B*(z+b)^k)=0 := by
      simp only [F,difference,IsRoot,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
        derivative_pow,derivative_add,derivative_X,add_zero,mul_one,Nat.add_one_sub_one,
        Nat.cast_add,Nat.cast_one,eval_sub,eval_mul,eval_C,eval_X,eval_add,eval_pow] at der
      linear_combination der
    have lower := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by simpa using dc))
    rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc,←lower] at zero
    exact ab (add_left_cancel (mul_left_cancel₀ (mul_ne_zero au (pow_ne_zero _ za)) zero))
  change F.rootMultiplicity z=1
  omega

theorem inseparable_difference_root {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {a b A B z : K} (ab : a≠b) (au : A≠0) (bu : B≠0)
    {h e : ℕ} (hc : ¬p∣e) (root : (difference a b A B (e*p^h)).IsRoot z) :
    (difference a b A B (e*p^h)).rootMultiplicity z=p^h := by
  classical
  have hp : 0<p := (Fact.out : p.Prime).pos
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq A (show 0<p^h by positivity)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq B (show 0<p^h by positivity)
  have sides : difference a b A B (e*p^h)=(difference a b u v e)^(p^h) := by
    simp only [difference,sub_pow_char_pow,mul_pow,←C_pow,hu,hv,pow_mul]
  have hroot : (difference a b u v e).IsRoot z := by
    rw [sides,IsRoot,eval_pow] at root
    by_contra hn
    exact pow_ne_zero _ hn root
  have ep : 0<e := Nat.pos_of_ne_zero fun he => hc (he ▸ dvd_zero _)
  have un : u≠0 := fun he => au (hu.symm.trans (by rw [he,zero_pow (by positivity : p^h≠0)]))
  have vn : v≠0 := fun he => bu (hv.symm.trans (by rw [he,zero_pow (by positivity : p^h≠0)]))
  rw [sides,←count_roots,roots_pow,Multiset.count_nsmul,count_roots,simple_difference_root ab un vn
    ((CharP.cast_eq_zero_iff K p e).not.mpr hc) hroot]
  simp

#print axioms inseparable_difference_root
end
end Arxiv.«2211.10788».IndexFactorCensus
