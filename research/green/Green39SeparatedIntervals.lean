import Mathlib

/-! # Counting fixed-size subsets of an interval with no consecutive entries -/

open Finset
open scoped Classical

namespace Green39SeparatedIntervals

def separated (A : Finset ℕ) : Prop := ∀ a ∈ A, a+1 ∉ A

noncomputable def paths (n k : ℕ) : Finset (Finset ℕ) :=
  ((range n).powersetCard k).filter separated

@[simp] theorem path_mem {n k : ℕ} {A : Finset ℕ} :
    A ∈ paths n k ↔ A ⊆ range n ∧ A.card = k ∧ separated A := by
  simp [paths, and_assoc]

private theorem last_step (n k : ℕ) :
    (paths (n+2) (k+1)).card ≤ (paths (n+1) (k+1)).card + (paths n k).card := by
  classical
  have sub : paths (n+2) (k+1) ⊆ paths (n+1) (k+1) ∪ (paths n k).image (insert (n+1)) := by
    intro A h
    obtain ⟨within,size,sep⟩ := path_mem.mp h
    by_cases last : n+1∈A
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨A.erase (n+1),path_mem.mpr ⟨?_,?_,?_⟩,insert_erase last⟩
      · intro a ha
        obtain ⟨ne,mem⟩ := mem_erase.mp ha
        have lt := mem_range.mp (within mem)
        have diff : a≠n := by rintro rfl;exact sep a mem last
        exact mem_range.mpr (by omega)
      · rw [card_erase_of_mem last,size];omega
      · intro a ha hnext
        exact sep a (mem_of_mem_erase ha) (mem_of_mem_erase hnext)
    · apply mem_union_left
      apply path_mem.mpr ⟨?_,size,sep⟩
      intro a ha
      have lt := mem_range.mp (within ha)
      have diff : a≠n+1 := by rintro rfl;exact last ha
      exact mem_range.mpr (by omega)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem path_count (n k : ℕ) : (paths n k).card ≤ (n+1-k).choose k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases big : n<k
    · have empty : paths n k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A h
        obtain ⟨sub,size,_⟩ := path_mem.mp h
        have lower := card_le_card sub
        simp only [card_range,size] at lower
        omega
      simp [empty]
    have raw : (paths n k).card ≤ n.choose k := by
      simpa [paths] using (card_filter_le (s:=(range n).powersetCard k) (p:=separated))
    cases k with
    | zero => simpa using raw
    | succ k =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero =>
          have eq : k=0 := by omega
          subst k
          exact raw
        | succ n =>
          have enough : k≤n+1 := by omega
          have a := ih (n+1) (by omega) (k+1)
          have b := ih n (by omega) k
          have step :=  (last_step n k).trans (Nat.add_le_add a b)
          have e : n+1+1-(k+1)=n+1-k := by omega
          have f : n+1+1+1-(k+1)=(n+1-k)+1 := by omega
          rw [e] at step
          rw [f,Nat.choose_succ_succ]
          exact le_trans step (le_of_eq (Nat.add_comm ..))

#print axioms path_count

end Green39SeparatedIntervals
