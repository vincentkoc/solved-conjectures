import HosoyaDicksonDivisorTests
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Trace lifts and Frobenius orientation for Dickson polynomials over a prime field. -/
namespace Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace
open Polynomial

lemma lift_trace {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ u : K, u ≠ 0 ∧ u + u⁻¹ = x := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X^2-C x*X+1 : K[X])
    (by have h : (X^2-C x*X+1 : K[X]).degree = 2 := by compute_degree!
        rw [h]; decide)
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hu
  have h : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨u,h,?_⟩
  field_simp
  linear_combination hu

lemma D_lift {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (n : ℕ) :
    D n (u+u⁻¹) = u^n+(u^n)⁻¹ := by
  simpa [D,inv_pow] using dickson_one_one_eval_add_inv u u⁻¹ (mul_inv_cancel₀ hu) n

lemma trace_two {K : Type*} [Field K] {v : K} (hv : v≠0) :
    v+v⁻¹=2 ↔ v=1 := by
  constructor
  · intro h
    field_simp at h
    have sq : (v-1)^2=0 := by linear_combination h
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp sq)
  · rintro rfl; norm_num

abbrev tr {K : Type*} [Field K] (v : K) := v+v⁻¹

lemma same_trace {K : Type*} [Field K] {a b : K} (ha : a≠0) (hb : b≠0) :
    tr a = tr b ↔ a=b ∨ a=b⁻¹ := by
  constructor
  · intro h
    change a+a⁻¹=b+b⁻¹ at h
    field_simp at h
    have prod : (a-b)*(a*b-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp prod with eq|eq
    · exact Or.inl (sub_eq_zero.mp eq)
    · exact Or.inr ((show a=b⁻¹ ↔ a*b=1 by rw [←one_div,eq_div_iff hb]).mpr (sub_eq_zero.mp eq))
  · rintro (rfl|rfl) <;> simp [tr,add_comm]

def orient {K : Type*} [Field K] (b : Bool) (v : K) := if b then v⁻¹ else v
def torusSize (p : ℕ) (b : Bool) := if b then p+1 else p-1

lemma orient_pow {K : Type*} [Field K] (b : Bool) (v : K) (n : ℕ) :
    (orient b v)^n = orient b (v^n) := by cases b <;> simp [orient,inv_pow]

lemma in_torus {K : Type*} [Field K] {p : ℕ} (hp : 0<p) (b : Bool) {v : K} (hv : v≠0) :
    v^(torusSize p b)=1 ↔ v^p=orient b v := by
  cases b with
  | false =>
    simp only [torusSize,orient,if_false,Bool.false_eq_true]
    have e : p=p-1+1 := by omega
    conv_rhs => lhs; rw [e,pow_succ]
    exact (mul_left_inj' hv).symm.trans (by simp)
  | true =>
    simp only [torusSize,orient,if_true,pow_succ]
    rw [←one_div,eq_div_iff hv]

lemma prime_field_fixed {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (y : ZMod p) : (algebraMap (ZMod p) K y)^p = algebraMap (ZMod p) K y := by
  rw [←map_pow,ZMod.pow_card]

lemma trace_orientation {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {v : K} (hv : v≠0) {y : ZMod p}
    (eq : tr v = algebraMap (ZMod p) K y) : v^p=v ∨ v^p=v⁻¹ := by
  apply (same_trace (pow_ne_zero p hv) hv).mp
  have h := congrArg (·^p) eq
  rw [prime_field_fixed] at h
  simpa [tr,add_pow_char,inv_pow,←eq] using h

lemma descend_trace {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {v : K} {b : Bool} (h : v^p=orient b v) :
    ∃ x : ZMod p, algebraMap (ZMod p) K x = tr v := by
  have fix : (tr v)^p=tr v := by
    cases b <;> simp [tr,add_pow_char,inv_pow,h,orient,add_comm]
  obtain ⟨i,eq⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr fix)
  exact ⟨(i:ZMod p),by simpa using eq⟩

lemma opposite {K : Type*} [Field K] {p : ℕ} {t d : K} (b : Bool) (k : ℕ)
    (ht : t^p=orient b t) (hd : d^p=orient (!b) d)
    (hit : d^k=t ∨ d^k=t⁻¹) : t=t⁻¹ := by
  have h : (d^k)^p=orient (!b) (d^k) := by rw [←pow_mul,Nat.mul_comm,pow_mul,hd,orient_pow]
  rcases hit with hit|hit <;> rw [hit] at h
  · rw [ht] at h
    cases b <;> simpa [orient,eq_comm] using h
  · rw [inv_pow,ht] at h
    cases b <;> simpa [orient,eq_comm] using h

end Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace

#print axioms Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace.lift_trace
#print axioms Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace.trace_orientation
#print axioms Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace.descend_trace
#print axioms Arxiv.«2211.10788».DicksonDivisors.PrimeFieldTrace.opposite
