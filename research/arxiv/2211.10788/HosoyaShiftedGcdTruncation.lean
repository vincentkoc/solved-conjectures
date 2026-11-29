import HosoyaShiftedTailEstimate

/-! Divisibility of the shifted index–Hosoya gcd after finite truncation. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset IndexDivisors ShiftedPrimeTails
noncomputable section

def value (c r d n : ℕ) := (n+c).gcd (lucasFibonacciSum (r+d*(n+c)))

def clipped (M c r d n : ℕ) := M.gcd (value c r d n)

def period (M : ℕ) := M*returnRank M

theorem period_pos {M : ℕ} (mp : 0<M) : 0<period M := by
  let _ : NeZero M := ⟨mp.ne'⟩
  exact Nat.mul_pos mp (by simpa [returnRank,mp.ne'] using (rank_properties M 1).1)

theorem clipped_periodic {M : ℕ} (mp : 0<M) (c r d : ℕ) :
    Function.Periodic (clipped M c r d) (period M) := by
  let _ : NeZero M := ⟨mp.ne'⟩
  have fib : M∣Nat.fib (returnRank M) := by simpa [returnRank,mp.ne'] using (rank_properties M 1).2
  have rank : returnRank M∣d*period M := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have step := fib.trans (Nat.fib_dvd _ _ rank)
  intro n
  have iff (a : ℕ) : a∣clipped M c r d (n+period M) ↔ a∣clipped M c r d n := by
    simp only [clipped,value,Nat.dvd_gcd_iff]
    apply and_congr_right
    intro am
    have per : a∣period M := am.trans (dvd_mul_right M (returnRank M))
    rw [show n+period M+c=n+c+period M by omega,
      show r+d*(n+c+period M)=(r+d*(n+c))+d*period M by ring,
      lucasFibonacciSum_dvd_shift_iff (am.trans step),←Nat.dvd_add_iff_left per]
  exact Nat.dvd_antisymm ((iff _).mp (dvd_refl _)) ((iff _).mpr (dvd_refl _))

/-- Failure of a factorial cutoff forces either a large common prime or a
high power of one of the finitely many smaller primes in the shifted seed. -/
theorem clipping_obstruction {B e j c r d p : ℕ} (hp : p.Prime) (cover : B^e≤j)
    (bad : clipped j.factorial c r d p≠value c r d p) :
    (∃ q∈commonPrimes c r d p,B≤q) ∨ ∃ q∈B.primesLE,q^e∣p+c := by
  have fail : ¬value c r d p∣j.factorial := fun dv => bad (Nat.gcd_eq_right dv)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at fail
  push Not at fail
  obtain ⟨q,k,pr,vg,miss⟩ := fail
  have kp : 0<k := by cases k with
    | zero => simp at miss
    | succ k => omega
  have qv := (dvd_pow_self q kp.ne').trans vg
  obtain ⟨qd,qu⟩ := Nat.dvd_gcd_iff.mp qv
  by_cases hi : B≤q
  · exact Or.inl ⟨q,(common_iff hp pr).mpr ⟨qd,qu⟩,hi⟩
  have ek : e≤k := by
    by_contra! low
    exact miss (Nat.dvd_factorial (pow_pos pr.pos k)
      (((Nat.pow_le_pow_left (by omega : q≤B) k).trans (Nat.pow_le_pow_right (by have := pr.pos;omega) low.le)).trans cover))
  exact Or.inr ⟨q,Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
    ((pow_dvd_pow q ek).trans vg).trans (Nat.gcd_dvd_left ..)⟩

#print axioms clipped_periodic
#print axioms clipping_obstruction
end
end Arxiv.«2211.10788».ShiftedGcdLaw
