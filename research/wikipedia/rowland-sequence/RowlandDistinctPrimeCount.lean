import RowlandPrimeWindows

/-! A quantitative lower bound for the number of distinct prime jumps in the
original Rowland sequence, starting beyond any prescribed index. -/

open Finset

namespace RowlandSequence.IncrementWindows

def horizon (A j : ℕ) := (2*A+1)^(2^j)

private theorem horizon_succ (A j : ℕ) : horizon A (j+1) = horizon A j * horizon A j := by
  simp [horizon, pow_succ, Nat.mul_two, pow_add]

theorem many_primes (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    (A : ℕ) (hA : 3 ≤ A) (j : ℕ) :
    ∃ S : Finset ℕ, S.card = j ∧
      (∀ p ∈ S, p.Prime ∧ ∃ n ∈ Ioc A (horizon A j), rowlandDiff n = p) ∧
      (∏ p ∈ S, p) + 2*A ≤ horizon A j := by
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp [horizon]; omega⟩
  | succ j ih =>
    obtain ⟨S, card, witness, budget⟩ := ih
    let P := ∏ p ∈ S, p
    let T := horizon A j
    change P + 2*A ≤ T at budget
    have hP : 0 < P := prod_pos (fun p hp => (witness p hp).1.pos)
    obtain ⟨n, hn, prime, missing⟩ := prime_escape oneOrPrime hA hP
      (K := T) (by omega)
    let p := rowlandDiff n
    have fresh : p ∉ S := fun hin => missing (dvd_prod_of_mem id hin)
    have nn := mem_Ioc.mp hn
    have pn : p ≤ n := by
      obtain ⟨i, rfl⟩ : ∃ i, n = i+2 := ⟨n-2, by omega⟩
      exact (increment i).le.trans (Nat.gcd_le_left _ (by omega))
    have mono : T ≤ T*T := Nat.le_mul_of_pos_right _ (by omega)
    rw [horizon_succ]
    refine ⟨insert p S, by simp [fresh, card], ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨prime, n, mem_Ioc.mpr ⟨nn.1, nn.2.trans mono⟩, rfl⟩
      · obtain ⟨pr, k, hk, e⟩ := witness q hq
        exact ⟨pr, k, mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans mono⟩, e⟩
    · rw [prod_insert fresh]
      change p * P + 2*A ≤ T*T
      calc
        _ ≤ T*P + T*(2*A) := Nat.add_le_add (Nat.mul_le_mul_right _ (pn.trans nn.2))
          (Nat.le_mul_of_pos_left _ (by omega))
        _ = T*(P+2*A) := (Nat.mul_add ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ budget

/-- The number of distinct prime values among the actual increments in the indicated
translated interval is at least `j`. -/
theorem distinct_count (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    (A : ℕ) (hA : 3 ≤ A) (j K : ℕ) (hK : horizon A j ≤ K) :
    j ≤ (((Ioc A K).image rowlandDiff).filter Nat.Prime).card := by
  obtain ⟨S, hcard, hs, _⟩ := many_primes oneOrPrime A hA j
  rw [← hcard]
  apply card_le_card
  intro p hp
  obtain ⟨prime, n, hn, eq⟩ := hs p hp
  exact mem_filter.mpr ⟨mem_image.mpr ⟨n, mem_Ioc.mpr
    ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hK⟩, eq⟩, prime⟩

#print axioms RowlandSequence.IncrementWindows.many_primes
#print axioms RowlandSequence.IncrementWindows.distinct_count

end RowlandSequence.IncrementWindows
