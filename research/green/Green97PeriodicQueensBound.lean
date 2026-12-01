import Green97ExceptionalIndexBounds
import Green97GraphTranslationStabilizer

/-! A finite bound for exceptional toroidal queen boards with any nonidentity translation. -/

namespace Green97PeriodicQueensBound

open Green97 Green97ToroidalBoardCount Green97RowTranslationSubgroup Green97GraphTranslationStabilizer
open Green97TranslationFixedCount Green97StabilizerInversion Green97ExceptionalIndexBounds

open scoped Classical

noncomputable def periodicCount (n : ℕ) [NeZero n] : ℕ :=
  restrictedCount n (fun f ↦ 1 < Nat.card (graphStabilizer f))

theorem index_proper (n : ℕ) [NeZero n] (f : ZMod n → ZMod n) :
    (rowGroup f).index < n ↔ 1 < Nat.card (graphStabilizer f) := by
  rw [card_stabilizer]
  have h := (rowGroup f).card_mul_index
  rw [Nat.card_zmod] at h
  have hn : 0 < n := NeZero.pos n
  have hi : 0 < (rowGroup f).index := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h; omega
  have e : 1 * (rowGroup f).index < Nat.card (rowGroup f) * (rowGroup f).index ↔
      1 < Nat.card (rowGroup f) := Nat.mul_lt_mul_right hi
  simpa only [one_mul, h] using e

theorem indexFamily_count (n : ℕ) [NeZero n] (I : Finset ℕ) :
    (∑ d ∈ I, exactIndex n d) =
      restrictedCount n (fun f ↦ (rowGroup f).index ∈ I) := by
  let boards := Finset.univ.filter (IsToroidalQueens (n := n))
  let indexOf := fun σ ↦ (rowGroup (columns n σ)).index
  simpa only [boards, indexOf, Finset.filter_filter, exactIndex, restrictedCount] using
    Finset.sum_card_fiberwise_eq_card_filter boards I indexOf

theorem periodic_sum (n : ℕ) [NeZero n] : periodicCount n =
    ∑ d ∈ n.properDivisors, exactIndex n d := by
  rw [indexFamily_count, periodicCount]
  congr 1
  funext f
  apply propext
  rw [Nat.mem_properDivisors, index_proper]
  exact (and_iff_right (by simpa only [Nat.card_zmod] using (rowGroup f).index_dvd_card)).symm

/-- The least prime factor controls the exponent uniformly in every composite admissible degree. -/
theorem periodic_le (n : ℕ) [NeZero n] : periodicCount n ≤ n^2 * n^(n/n.minFac) := by
  rw [periodic_sum]
  apply index_family_bound
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hd).1, NeZero.ne n⟩
  · intro d hd
    obtain ⟨dv, lt⟩ := Nat.mem_properDivisors.mp hd
    obtain ⟨m, hm⟩ := dv
    have hm' : 1 < m := by
      by_contra! hl
      interval_cases m <;> simp_all
    have hmn : m ∣ n := ⟨d, hm.trans (mul_comm _ _)⟩
    have hle : n.minFac ≤ m := Nat.minFac_le_of_dvd hm' hmn
    apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr
    simpa only [← hm] using Nat.mul_le_mul_left d hle

end Green97PeriodicQueensBound
