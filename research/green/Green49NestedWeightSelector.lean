import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # One set simultaneously maximizes overlap with every weight sublevel -/

open Finset
open scoped Classical

namespace Green49NestedWeightSelector

/-- Choosing the lightest available point at each step saturates every nested sublevel. -/
theorem exists_lightest {ι : Type*} (s : Finset ι) (w : ι → ℕ) (m : ℕ) :
    ∃ B ⊆ s, B.card ≤ m ∧ ∀ k,
      (B.filter (fun x => w x ≤ k)).card = min m (s.filter (fun x => w x ≤ k)).card := by
  classical
  induction m with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨B, sub, budget, count⟩ := ih
    by_cases more : (s \ B).Nonempty
    · obtain ⟨a, ha, least⟩ := exists_min_image (s \ B) w more
      obtain ⟨as, ab⟩ := mem_sdiff.mp ha
      refine ⟨insert a B, insert_subset as sub, ?_, fun k => ?_⟩
      · rw [card_insert_of_notMem ab]
        omega
      by_cases low : w a ≤ k
      · have strict : B.filter (fun x => w x ≤ k) ⊂ s.filter (fun x => w x ≤ k) := by
          refine (ssubset_iff_of_subset (filter_subset_filter _ sub)).mpr ⟨a, ?_, ?_⟩
          · exact mem_filter.mpr ⟨as, low⟩
          · exact fun h => ab (mem_filter.mp h).1
        have lt := card_lt_card strict
        rw [filter_insert, if_pos low, card_insert_of_notMem (fun h => ab (mem_filter.mp h).1)]
        have h := count k
        omega
      · have same : B.filter (fun x => w x ≤ k) = s.filter (fun x => w x ≤ k) := by
          apply Subset.antisymm (filter_subset_filter _ sub)
          intro x hx
          obtain ⟨hs, small⟩ := mem_filter.mp hx
          apply mem_filter.mpr
          refine ⟨?_, small⟩
          by_contra missing
          exact low ((least x (mem_sdiff.mpr ⟨hs, missing⟩)).trans small)
        rw [filter_insert, if_neg low, same]
        have le := (card_le_card (filter_subset (fun x => w x ≤ k) B)).trans budget
        rw [same] at le
        omega
    · have eq : s = B := by
        apply Subset.antisymm _ sub
        intro x hx
        by_contra no
        exact more ⟨x, mem_sdiff.mpr ⟨hx, no⟩⟩
      subst s
      exact ⟨B, Subset.rfl, by omega, fun k => by
        have le := (card_le_card (filter_subset (fun x => w x ≤ k) B)).trans budget
        omega⟩

end Green49NestedWeightSelector

#print axioms Green49NestedWeightSelector.exists_lightest
