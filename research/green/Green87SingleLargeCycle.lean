import Green87HarmonicDegreeObstruction

/-! A subpartition of sum k uses at most one part longer than k/2. -/

namespace Green87SingleLargeCycle

open Multiset Green87HarmonicDegreeObstruction

def low (k : ℕ) (m : Multiset ℕ) : Multiset ℕ := m.filter (· ≤ k/2)

theorem low_le (k : ℕ) (m : Multiset ℕ) : low k m ≤ m := Multiset.filter_le _ _

theorem in_low {k : ℕ} {m t : Multiset ℕ} (sub : t ≤ m) (small : ∀ j∈t, j ≤ k/2) :
    t ≤ low k m := by
  apply Multiset.le_iff_count.mpr
  intro j
  by_cases hj : j ≤ k/2
  · simpa [low,Multiset.count_filter,hj] using Multiset.count_le_of_le j sub
  · have no : j ∉ t := fun h => hj (small _ h)
    simp [Multiset.count_eq_zero_of_notMem no]

theorem split {k : ℕ} {m : Multiset ℕ} :
    Hits m k ↔ Hits (low k m) k ∨ ∃ j, k/2 < j ∧ j ≤ k ∧ j ∈ m ∧ Hits (low k m) (k-j) := by
  constructor
  · rintro ⟨t,sub,sz⟩
    by_cases small : ∀ j∈t, j ≤ k/2
    · exact Or.inl ⟨t,in_low sub small,sz⟩
    · push Not at small
      obtain ⟨j,hj,large⟩ := small
      have sub' := (Multiset.erase_le j t).trans sub
      have whole := congrArg Multiset.sum (Multiset.cons_erase hj)
      rw [Multiset.sum_cons,sz] at whole
      refine Or.inr ⟨j,large,by omega,Multiset.subset_of_le sub hj,t.erase j,in_low sub' ?_,by omega⟩
      intro i hi
      have bound := Multiset.le_sum_of_mem hi
      omega
  · rintro (⟨t,sub,eq⟩|⟨j,high,small,hj,t,sub,eq⟩)
    · exact ⟨t,sub.trans (low_le _ _),eq⟩
    · have no : j∉t := fun h => (not_le.mpr high) (Multiset.mem_filter.mp (Multiset.subset_of_le sub h)).2
      refine ⟨j ::ₘ t,Multiset.le_iff_count.mpr ?_,by rw [sum_cons,eq]; omega⟩
      intro v
      by_cases h : v=j
      · subst v
        simp [Multiset.count_eq_zero_of_notMem no]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Multiset.count_pos.mpr hj))
      · simpa [Multiset.count_cons,h] using Multiset.count_le_of_le v (sub.trans (low_le _ _))

end Green87SingleLargeCycle

#print axioms Green87SingleLargeCycle.low
#print axioms Green87SingleLargeCycle.low_le
#print axioms Green87SingleLargeCycle.in_low
#print axioms Green87SingleLargeCycle.split
