import HosoyaPrimeAtomTwelve

/-! Exact arithmetic obstruction to a prime upper value on the
shifted prime inputs where the unit atom vanishes. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset ShiftedGcdLaw

theorem blocked_prime_value {c r d p : ℕ} (dp : 0<d) (pr : p.Prime) (ob : blocked c r d)
    (term : (lucasFibonacciSum (r+d*(p+c))).Prime) : p=2 ∨ p=3 := by
  have increasing : StrictMono lucasFibonacciSum := fun _ _ h =>
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.fib_mono h.le)) (Nat.fib_add_two_strictMono h)
  have lower (j : ℕ) : j<lucasFibonacciSum j := by
    induction j with
    | zero => decide
    | succ j ih => exact (Nat.succ_le_of_lt ih).trans_lt (increasing (Nat.lt_succ_self j))
  have small : p+c<lucasFibonacciSum (r+d*(p+c)) :=
    lt_of_le_of_lt (by nlinarith [Nat.mul_le_mul_right (p+c) dp] : p+c≤r+d*(p+c)) (lower _)
  have h : p∈witnesses c r d 1 := ⟨pr,(term.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := pr.pos;omega) small)).symm⟩
  have dv := no_local_witness (by decide : 0<12) (by decide) (one_dvd 12) (fun hit => (unit_test ..).mp hit ob) h
  have tiny : ∀ v : Fin 13, v.val.Prime → v.val∣12 → v.val=2 ∨ v.val=3 := by decide
  exact tiny ⟨p,by have := Nat.le_of_dvd (by decide : 0<12) dv;omega⟩ pr dv

#print axioms blocked_prime_value
end Arxiv.«2211.10788».PrimeGcdAtoms
