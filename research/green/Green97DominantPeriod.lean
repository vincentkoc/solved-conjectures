import Green97PeriodicQueensBound

/-! The least prime period gives a main term for the number of periodic boards. -/

namespace Green97DominantPeriod

open Green97 Green97ToroidalBoardCount Green97RowTranslationSubgroup Green97GraphTranslationStabilizer
open Green97TranslationFixedCount Green97StabilizerInversion Green97ExceptionalIndexBounds
open Green97PeriodicQueensBound

open scoped Classical

variable (n : ℕ) [NeZero n]

theorem weight_le_periodic {d : ℕ} (hd : d ∣ n) (hlt : d < n) : weight n d ≤ periodicCount n := by
  rw [← indexDividing_formula n d hd]
  unfold indexDividing periodicCount restrictedCount
  apply Finset.card_le_card
  intro σ hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  exact ⟨hs.1, (index_proper n _).mp ((Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
    hs.2).trans_lt hlt)⟩

theorem second_index {d : ℕ} (hd : d ∈ n.properDivisors) (hne : d ≠ n/n.minFac) :
    d ≤ n/(n.minFac+1) := by
  obtain ⟨dv, lt⟩ := Nat.mem_properDivisors.mp hd
  obtain ⟨m, hm⟩ := dv
  have hm' : 1 < m := by
    by_contra! hl
    interval_cases m <;> simp_all
  have hmn : m ∣ n := ⟨d, hm.trans (mul_comm _ _)⟩
  have hle := Nat.minFac_le_of_dvd hm' hmn
  have ne : n.minFac ≠ m := by
    rintro he
    exact hne (by rw [he]; exact (Nat.div_eq_of_eq_mul_left (by omega) hm).symm)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  simpa only [← hm] using Nat.mul_le_mul_left d (show n.minFac+1 ≤ m by omega)

/-- On every board size `n > 1`, this bounds the discrepancy from the explicit
fixed-divisor term by the contribution of all remaining indices. -/
theorem dominant_period (hn : 1 < n) :
    weight n (n/n.minFac) ≤ periodicCount n ∧
    periodicCount n ≤ weight n (n/n.minFac) + n^2 * n^(n/(n.minFac+1)) := by
  let d := n/n.minFac
  have hd : d ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  have hl : d < n := Nat.div_lt_self (by omega) (Nat.minFac_prime hn.ne').one_lt
  have hm : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd,hl⟩
  refine ⟨weight_le_periodic n hd hl, ?_⟩
  rw [periodic_sum]
  have he := Finset.sum_erase_add n.properDivisors (exactIndex n) hm
  rw [← he, add_comm]
  apply Nat.add_le_add (exactIndex_le n d hd)
  apply index_family_bound
  · intro i hi
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (Finset.mem_of_mem_erase hi)).1, NeZero.ne n⟩
  · intro i hi
    exact second_index n (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

end Green97DominantPeriod
