import HosoyaSplitDivisorIndex
import HosoyaDicksonPrimeSupport

/-! At a regular split prime the source index is the Fibonacci coindex.
Divisibility of the two discrete-log indices characterizes actual support. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity.Logs
open PrimaryObstructions QuinticTests DicksonDivisors
noncomputable section
variable {p : ℕ} [Fact p.Prime] (L : Logs p)

theorem order_rank (large : 11<p) :
    orderOf ((L.g:ZMod p)^L.a) = fibonacciStepRank p 1 := by
  let x := (L.g:ZMod p)^L.a
  have nz : x≠0 := pow_ne_zero _ L.g.ne_zero
  have tx : traceValue x=(-3:ZMod p) := by simpa [x,L.src,level] using L.trace_coordinate large false
  have both (n : ℕ) : orderOf x ∣ n ↔ fibonacciStepRank p 1 ∣ n := by
    have trace_one : traceValue (x^n)=traceValue 1 ↔ x^n=1 := by
      simpa using (trace_eq (pow_ne_zero _ nz) (one_ne_zero : (1:ZMod p)≠0))
    rw [orderOf_dvd_iff_pow_eq_one,←trace_one,←eval_trace nz,tx,
      show traceValue (1:ZMod p)=2 by norm_num [traceValue]]
    exact base_two (by omega) n
  exact Nat.dvd_antisymm ((both _).mpr dvd_rfl) ((both _).mp dvd_rfl)

theorem coindex_eq (large : 11<p) : coindex p=(p-1).gcd L.a := by
  have pos : 0<p-1 := by omega
  have eq := L.order_rank large
  rw [←Units.val_pow_eq_pow_val,orderOf_units,orderOf_pow,←orderOf_units,L.order] at eq
  have d := Nat.gcd_dvd_left (p-1) L.a
  rw [coindex,←eq,if_pos (Nat.div_dvd_of_dvd d),Nat.div_div_self d pos.ne']

theorem divisor_iff (large : 11<p) :
    (∃ n, p∣lucasFibonacciSum n) ↔ (p-1).gcd L.a ∣ (p-1).gcd L.b := by
  refine ⟨L.divisor_index large,fun h => ?_⟩
  apply (coindex_divisor_iff (by omega) (by omega)).mpr
  let u := (p-1).gcd L.a
  have up : 0<u := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨y,hy⟩ := (L.power_test up (Nat.gcd_dvd_left ..) L.b).mpr
    (dvd_trans h (Nat.gcd_dvd_right ..))
  have ny : y≠0 := by rintro rfl;rw [zero_pow up.ne'] at hy;exact (pow_ne_zero _ L.g.ne_zero) hy.symm
  refine ⟨traceValue y,?_⟩
  have ty := L.trace_coordinate large true
  rw [L.coindex_eq large,eval_trace ny,hy,L.tgt,ty]
  change 11*(27/11:ZMod p)=27
  have ne : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  field_simp

#print axioms order_rank
#print axioms coindex_eq
#print axioms divisor_iff
end
end Arxiv.«2211.10788».HosoyaSplitDensity.Logs

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open DicksonDivisors
open scoped Classical
noncomputable section

def sourceTest (q p : ℕ) : Prop := ∃ h : Fact p.Prime,
  11<p ∧ IsSquare (5:ZMod p) ∧ q∣@coindex p h

def sourcePrimes (q X : ℕ) := X.primesLE.filter (sourceTest q)

def largeSource (Y X : ℕ) := X.primesLE.filter fun p =>
  ∃ q, q.Prime ∧ Y<q ∧ sourceTest q p

#print axioms sourcePrimes
end
end Arxiv.«2211.10788».HosoyaSplitDensity
