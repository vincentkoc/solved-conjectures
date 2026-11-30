import FormalConjectures.Wikipedia.Grimm
import Mathlib.NumberTheory.SmoothNumbers

/-! Smooth-number bounds for intervals without a prime representation. -/
namespace Grimm.SmoothIntervals
open Finset

def represented (n k : ℕ) : Prop :=
  ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n+i

theorem represented_of_no_smooth {n k : ℕ}
    (rough : ∀ i : Fin k, n+i.val ∉ Nat.smoothNumbers k) : represented n k := by
  classical
  have each (i : Fin k) : ∃ p : ℕ, p.Prime ∧ p ∣ n+i.val ∧ k ≤ p := by
    have h := rough i
    rw [Nat.mem_smoothNumbers'] at h
    push Not at h
    exact h
  choose f prime divides large using each
  have inject : Function.Injective f := by
    intro i j eq
    have hi := Nat.modEq_zero_iff_dvd.mpr (divides i)
    have hj := Nat.modEq_zero_iff_dvd.mpr (divides j)
    rw [←eq] at hj
    have h := Nat.ModEq.add_left_cancel' n (hi.trans hj.symm)
    apply Fin.ext
    change i.val % f i = j.val % f i at h
    simpa only [Nat.mod_eq_of_lt (i.isLt.trans_le (large i)),
      Nat.mod_eq_of_lt (j.isLt.trans_le (large i))] using h
  exact ⟨⟨f,inject⟩,fun i => ⟨prime i,divides i⟩⟩

noncomputable def failures (X k : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n => ¬ represented n k

theorem failures_le_smooth (X k : ℕ) :
    (failures X k).card ≤ k*(Nat.smoothNumbersUpTo (X+k) k).card := by
  classical
  let D := (Nat.smoothNumbersUpTo (X+k) k) ×ˢ (range k)
  have sub : failures X k ⊆ D.image (fun z => z.1-z.2) := by
    intro n hn
    have ⟨hm,fail⟩ := mem_filter.mp hn
    have hit : ∃ i : Fin k, n+i.val ∈ Nat.smoothNumbers k := by
      by_contra! h
      exact fail (represented_of_no_smooth h)
    obtain ⟨i,hi⟩ := hit
    apply mem_image.mpr
    refine ⟨(n+i.val,i.val),mem_product.mpr ⟨?_,mem_range.mpr i.isLt⟩,by simp⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hm).2;have := i.isLt; omega),hi⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp [D,Nat.mul_comm]))

#print axioms Grimm.SmoothIntervals.represented_of_no_smooth
#print axioms Grimm.SmoothIntervals.failures_le_smooth
end Grimm.SmoothIntervals
