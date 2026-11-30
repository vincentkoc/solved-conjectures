import LehmerTotientPrimeFactorCount
import LehmerTotientUniformCount

/-! # An unconditional count for the original Lehmer witnesses -/

open Finset Real
namespace LehmerTotient.WitnessCounts

noncomputable def originalWitnesses (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter IsWitness

theorem mem_originalWitnesses {X n : ℕ} : n ∈ originalWitnesses X ↔
    n ≤ X ∧ 1 < n ∧ ¬Prime n ∧ n.totient ∣ n-1 := by
  classical
  simp only [originalWitnesses,IsWitness,Nat.prime_iff,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨_,h⟩,a,b,c⟩
    exact ⟨h,a,b,c⟩
  · rintro ⟨h,a,b,c⟩
    exact ⟨⟨by omega,h⟩,a,b,c⟩

theorem original_count {X : ℕ} (hx : 1 < log (X:ℝ)) :
    ((originalWitnesses X).card:ℝ) ≤ (6+4*exp 1)*sqrt (7*X*log X/log (log X)) := by
  classical
  let u := log (X:ℝ)
  let h := u/log u
  have up : 1 < u := hx
  have lp : 0 < log u := Real.log_pos up
  have h1 : 1 ≤ h := (one_le_div lp).mpr (Real.log_le_self (by linarith))
  have xp : 0 < X := by
    by_contra! z
    norm_num [Nat.eq_zero_of_le_zero z] at hx
  let K := min X ⌈6*h⌉₊
  have kp : 0 < K := lt_min xp (Nat.ceil_pos.mpr (by linarith))
  have sub : originalWitnesses X ⊆ witnesses X K := by
    intro n hn
    obtain ⟨interval,w⟩ := mem_filter.mp hn
    obtain ⟨low,high⟩ := mem_Icc.mp interval
    have limit := prime_factor_count (n:=n) low high hx
    have kbound : (n.primeFactors.card:ℝ) ≤ 6*h := by
      simpa only [h,u,mul_div_assoc] using limit
    have small : n.primeFactors.card ≤ X := by
      have inc : n.primeFactors ⊆ Icc 1 n := fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,Nat.le_of_mem_primeFactors hp⟩
      have count := card_le_card inc
      rw [Nat.card_Icc] at count
      omega
    exact mem_filter.mpr ⟨interval,w,le_min small (by
      exact_mod_cast kbound.trans (Nat.le_ceil (6*h)))⟩
  have allCount : ((originalWitnesses X).card:ℝ) ≤ (witnesses X K).card := by
    exact_mod_cast card_le_card sub
  have maxK : (K:ℝ) ≤ 7*h := by
    have a : (K:ℝ) ≤ (⌈6*h⌉₊:ℕ) := by exact_mod_cast (min_le_right X ⌈6*h⌉₊)
    have b := Nat.ceil_lt_add_one (show 0 ≤ 6*h by linarith)
    linarith only [a,b,h1]
  have cost := uniform_count kp (min_le_left ..)
  have cap : (K:ℝ)*X ≤ 7*X*log X/log (log X) := by
    have b := mul_le_mul_of_nonneg_right maxK (Nat.cast_nonneg X)
    dsimp only [h,u] at b
    calc
      _ ≤ (7*(log (X:ℝ)/log (log (X:ℝ))))*X := b
      _ = _ := by ring
  exact allCount.trans (cost.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cap) (by positivity)))

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.mem_originalWitnesses
#print axioms LehmerTotient.WitnessCounts.original_count
