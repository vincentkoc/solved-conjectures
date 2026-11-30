import ProthExponentRows
import HosoyaRoughAffinePrimeCounts

/-! # Uniform upper sieve for prime values in a Proth exponent row -/

open Finset Real
namespace ProthPrime.Counting
open Arxiv.«2211.10788».NeighborRoughGaps

def candidates (e B K : ℕ) := (range K).filter fun k => ((B+k)*2^e+1).Prime

theorem finite_sieve {e z K : ℕ} (B : ℕ) (hz : 1 < z) (hK : (z^4)^4 ≤ K)
    (he : z ≤ 2^e) :
    ((candidates e B K).card:ℝ)*log ((z:ℝ)+1) ≤ 12*K := by
  let A := B*2^e+1
  have bound := progression_prime_count (A:=A) (W:=2^e) hz hK (by
    intro p hp hd
    obtain ⟨h,ne⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesLE h
    have ht := pr.dvd_of_dvd_pow hd
    have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ht
    exact ne (mem_singleton.mpr pe))
  have sub : candidates e B K ⊆ progressionPrimes z A (2^e) K := by
    intro k hk
    obtain ⟨hk,pr⟩ := mem_filter.mp hk
    have pos : 0 < B+k := by
      by_contra! h
      have zero : B+k=0 := by omega
      simp [zero] at pr
    have hlarge := Nat.mul_le_mul_right (2^e) (show 1 ≤ B+k from pos)
    have form : A+2^e*k=(B+k)*2^e+1 := by dsimp [A];ring
    exact mem_filter.mpr ⟨hk,by rw [form];exact ⟨by omega,pr⟩⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z]))).trans bound

/-- The bound applies on any interval of 2^r consecutive multipliers, uniformly
in the translation B and all larger exponents e. -/
theorem dyadic_sieve {r e : ℕ} (hr : 32 ≤ r) (he : r ≤ e) (B : ℕ) :
    ((candidates e B (2^r)).card:ℝ)*(r*log 2) ≤ 384*(2:ℝ)^r := by
  let j := r/16
  let z := 2^j
  have jpos : 0 < j := by dsimp [j];omega
  have hz : 1 < z := Nat.one_lt_pow jpos.ne' (by decide)
  have h4 : (z^4)^4 ≤ 2^r := by
    dsimp [z]; rw [← pow_mul,← pow_mul];apply Nat.pow_le_pow_right (by decide);dsimp [j];omega
  have he' : z ≤ 2^e := Nat.pow_le_pow_right (by decide) (by dsimp [j];omega)
  have h := finite_sieve B hz h4 he'
  have hp : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hl := log_le_log hp (by linarith : (z:ℝ) ≤ (z:ℝ)+1)
  have hlog : log (z:ℝ) = j*log 2 := by simp [z,log_pow]
  have hj : (r:ℝ) ≤ 32*j := by exact_mod_cast (show r ≤ 32*j by dsimp [j];omega)
  have ht := mul_le_mul_of_nonneg_right hj (log_nonneg (by norm_num : (1:ℝ)≤2))
  have hle : (r:ℝ)*log 2 ≤ 32*log ((z:ℝ)+1) := by linarith only [ht,hl,hlog]
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (candidates e B (2^r)).card (α:=ℝ))
  push_cast at h
  linarith only [hmul,h]

theorem row_bound {n : ℕ} (hn : 32 ≤ n) :
    ((row n (2^n)).card:ℝ)*(n*log 2) ≤ 384*(2:ℝ)^n := by
  have sub : row n (2^n) ⊆ candidates n 0 (2^n) := by
    intro k hk
    obtain ⟨hr,_,hp⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hr,by simpa using hp⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))).trans (dyadic_sieve hn le_rfl 0)

end ProthPrime.Counting

#print axioms ProthPrime.Counting.finite_sieve
#print axioms ProthPrime.Counting.dyadic_sieve
#print axioms ProthPrime.Counting.row_bound
