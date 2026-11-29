import Mathlib.RingTheory.Coprime.Lemmas
import Green51DerivativeCharacters

/-! # An odd signed sum of nonzero characters -/

namespace Green51FibreBalance
open Finset
open scoped Classical
theorem odd_combination {D : Type*} [Fintype D] [Zero D] [DecidableEq D]
    (w : D → ℤ) (t : ℤ) (two : Even (Fintype.card D))
    (pm : ∀ l : D, l ≠ 0 → w l = t ∨ w l = -t) :
    ∃ s : ℤ, Odd s ∧ (∑ l, w l) = w 0+t*s := by
  classical
  let U : Finset D := univ.erase 0
  let P := U.filter fun l => w l = t
  have eq (l : D) (hl : l ∈ U) : w l = t*(if w l = t then 1 else -1) := by
    obtain e|e := pm l (mem_erase.mp hl).1
    · simp [e]
    · split_ifs with h
      · simpa only [mul_one] using h
      · simpa only [mul_neg_one] using e
  have count : (∑ l ∈ U, (if w l = t then (1 : ℤ) else -1)) = 2*P.card-U.card := by
    have term (l : D) : (if w l = t then (1 : ℤ) else -1) = (if w l = t then 2 else 0)-1 := by
      split_ifs <;> decide
    simp only [term, sum_sub_distrib]
    simp [sum_ite, P, mul_comm]
  have card : U.card+1 = Fintype.card D := by
    simpa [U] using card_erase_add_one (s := univ) (mem_univ (0 : D))
  obtain ⟨b, hb⟩ := two
  refine ⟨2*P.card-U.card, ⟨(P.card : ℤ)-b, by omega⟩, ?_⟩
  have tail : ∑ l ∈ U, w l = t*(2*P.card-U.card) := by
    rw [← count, mul_sum]
    exact sum_congr rfl eq
  have full := sum_erase_add univ w (mem_univ (0 : D))
  change (∑ l ∈ U, w l)+w 0 = ∑ l, w l at full
  linarith
theorem cancel_odd (m : ℕ) {s t : ℤ} (odd : Odd s) (div : (2 : ℤ)^m ∣ t*s) : (2 : ℤ)^m ∣ t := by
  obtain ⟨j, rfl⟩ := odd
  have cop : IsCoprime (2 : ℤ) (2*j+1) := ⟨-j, 1, by ring⟩
  exact (cop.pow_left (m := m)).dvd_of_dvd_mul_right div
end Green51FibreBalance

#print axioms Green51FibreBalance.odd_combination
#print axioms Green51FibreBalance.cancel_odd
