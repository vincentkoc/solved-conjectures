import Mathlib

/-! A common multiple of shifted primes separating the small prime powers from the large factors. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

def largeShiftFactors (Z T k : ℕ) : Finset ℕ :=
  (Z/k).primesLE.filter fun q => T<q ∧ ((k*q+1).Prime ∨ (k*q-1).Prime)

def smoothPart (Z T : ℕ) : ℕ := ∏ q ∈ T.primesLE, q^(Nat.log q Z)

def shiftedMultiple (Z T K : ℕ) : ℕ :=
  smoothPart Z T * ∏ k ∈ range (K+1), ∏ q ∈ largeShiftFactors Z T k, q

theorem shifted_dvd_multiple {Z T K n : ℕ} (hn : 0<n) (hZ : n≤Z)
    (sq : Z≤T*T) (cut : Z≤T*K) (hp : (n+1).Prime ∨ (n-1).Prime) :
    n ∣ shiftedMultiple Z T K := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro q e hq hpow
  by_cases he : e=0
  · simp [he]
  have qdiv : q ∣ n := (dvd_pow_self q he).trans hpow
  have bounded := (Nat.le_of_dvd hn hpow).trans hZ
  by_cases small : q≤T
  · have mem : q ∈ T.primesLE := Nat.mem_primesLE.mpr ⟨small,hq⟩
    have exp := (Nat.le_log_iff_pow_le hq.one_lt (by omega : Z ≠ 0)).mpr bounded
    have ds : q^e ∣ smoothPart Z T := (pow_dvd_pow q exp).trans (dvd_prod_of_mem _ mem)
    exact dvd_mul_of_dvd_left ds _
  · have lt : T < q := by omega
    have emp : e=1 := by
      by_contra ne
      have h := Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ e)
      rw [pow_two] at h
      have big : T*T < q*q := Nat.mul_self_lt_mul_self lt
      omega
    rw [emp,pow_one]
    obtain ⟨k,hk⟩ := qdiv
    have pos : 0<k := by by_contra! h; interval_cases k; simp_all
    have kbound : k≤K := by
      by_contra! larger
      have := Nat.mul_lt_mul_of_pos_left larger (show 0<q from hq.pos)
      have := Nat.mul_le_mul_right K lt.le
      omega
    have kq : k*q=n := (Nat.mul_comm k q).trans hk.symm
    have mem : q ∈ largeShiftFactors Z T k := by
      apply mem_filter.mpr
      exact ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le pos).mpr (hk ▸ hZ),hq⟩,
        lt,by simpa only [kq] using hp⟩
    apply dvd_mul_of_dvd_right _ _
    exact (dvd_prod_of_mem (fun q : ℕ => q) mem).trans (dvd_prod_of_mem
      (fun j => ∏ q ∈ largeShiftFactors Z T j,q) (mem_range.mpr (by omega : k<K+1)))

theorem smoothPart_le (Z T : ℕ) (hz : 1≤Z) : smoothPart Z T ≤ Z^T := by
  calc
    _ ≤ ∏ _q ∈ T.primesLE,Z := prod_le_prod' (fun q _ => Nat.pow_log_le_self q (by omega))
    _ = Z^T.primesLE.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right hz (by
      have sub : T.primesLE ⊆ Icc 1 T := fun q h => mem_Icc.mpr
        ⟨(Nat.prime_of_mem_primesLE h).one_lt.le,Nat.le_of_mem_primesLE h⟩
      simpa using card_le_card sub)

#print axioms shifted_dvd_multiple
#print axioms smoothPart_le
end Arxiv.«2211.10788».RoughReturns
