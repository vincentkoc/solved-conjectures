import HosoyaPrimeIndexOrderCriterion

/-! Integral witnesses of controlled height for a short return of the target trace. -/
namespace Arxiv.«2211.10788».IsolatedPrimeDensity
open Polynomial DicksonDivisors AlmostPrimeSupport
noncomputable section

def targetPair : ℕ → ℕ × ℕ
  | 0 => (2,5)
  | n+1 => let (a,b) := targetPair n
           (11*a+b,55*a+16*b)

theorem increment_positive (n : ℕ) : 0<(targetPair n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [targetPair];omega

theorem trace_lower (n : ℕ) : 2*11^n≤(targetPair n).1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [targetPair,pow_succ];omega

def targetNorm (n : ℕ) := (targetPair n).1-2*11^n

theorem norm_positive {n : ℕ} (hn : 0<n) : 0<targetNorm n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := trace_lower m
  have := increment_positive m
  simp only [targetNorm,targetPair,pow_succ]
  omega

theorem trace_height (n : ℕ) :
    (targetPair n).1≤2^(7*n+3) ∧ (targetPair n).2≤2^(7*n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 7*(n+1)+3=7*n+3+7 by omega,pow_add]
    norm_num only [Nat.reducePow]
    simp only [targetPair]
    constructor <;> omega

theorem trace_recurrence (n : ℕ) :
    (targetPair (n+2)).1 + 121*(targetPair n).1 = 27*(targetPair (n+1)).1 := by
  simp only [targetPair]
  ring

theorem targetPair_mod {p : ℕ} [Fact p.Prime] (hp : p≠11) (n : ℕ) :
    ((targetPair n).1 : ZMod p)=11^n*D n (27/11 : ZMod p) := by
  have unit : (11:ZMod p)≠0 := by
    intro h
    have dv : p∣11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp dv)
  induction n using Nat.twoStepInduction with
  | zero => norm_num [targetPair,D,dickson_zero]
  | one => norm_num [targetPair,D,dickson_one];field_simp
  | more n ih jh =>
    have id : ((targetPair (n+2)).1 : ZMod p)+121*((targetPair n).1:ZMod p)=27*((targetPair (n+1)).1:ZMod p) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun m : ℕ => (m:ZMod p)) (trace_recurrence n)
    rw [ih,jh] at id
    have step : D (n+2) (27/11:ZMod p)=(27/11)*D (n+1) (27/11)-D n (27/11) := by
      simp [D,dickson_add_two]
    rw [step,pow_succ,pow_succ]
    linear_combination (norm := (field_simp; ring)) id

theorem divides_targetNorm {p : ℕ} [Fact p.Prime] (hp : p≠11) {n : ℕ} (h : targetOrder p ∣ n) :
    p∣targetNorm n := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [targetNorm,Nat.cast_sub (trace_lower n),targetPair_mod hp,(traceOrder_dvd_iff ..).mp h]
  push_cast
  ring

#print axioms norm_positive
#print axioms trace_height
#print axioms divides_targetNorm
end
end Arxiv.«2211.10788».IsolatedPrimeDensity
