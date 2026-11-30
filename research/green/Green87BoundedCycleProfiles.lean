import Green87SingleLargeCycle

/-! Capping each multiplicity at the target retains every positive-part
subpartition sum up to that target. -/

namespace Green87BoundedCycleProfiles

open Finset Multiset Green87SingleLargeCycle Green87HarmonicDegreeObstruction Green87RemovingCycleLengths

def lengths (k : ℕ) : Finset ℕ := Icc 1 (k/2)

def model (k : ℕ) (b : ℕ → ℕ) : Multiset ℕ := ∑ j∈lengths k, replicate (b j) j

theorem count_model (k : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    (model k b).count j=if j ∈ lengths k then b j else 0 := by
  classical
  simp [model,Multiset.count_sum',Multiset.count_replicate,Finset.sum_ite_eq']

theorem hits_iff {m : Multiset ℕ} {k q : ℕ} (hq : q ≤ k) (pos : 0∉m)
    (b : ℕ → ℕ) (profile : ∀ j∈lengths k, min (m.count j) k=b j) :
    Hits (low k m) q ↔ Hits (model k b) q := by
  constructor
  · rintro ⟨t,sub,sz⟩
    refine ⟨t,Multiset.le_iff_count.mpr ?_,sz⟩
    intro j
    by_cases ht : j∈t
    · have inc := Multiset.mem_filter.mp (Multiset.subset_of_le sub ht)
      have jp : 0<j := Nat.pos_of_ne_zero (fun eq => pos (eq ▸ inc.1))
      have jl : j∈lengths k := Finset.mem_Icc.mpr ⟨jp,inc.2⟩
      rw [count_model,if_pos jl,←profile j jl]
      apply le_min (Multiset.count_le_of_le j (sub.trans (low_le _ _)))
      have sz' := sum_drop j t
      have le' : t.count j ≤ j*t.count j := by simpa using Nat.mul_le_mul_right (t.count j) jp
      omega
    · simp [Multiset.count_eq_zero_of_notMem ht]
  · rintro ⟨t,sub,sz⟩
    refine ⟨t,Multiset.le_iff_count.mpr ?_,sz⟩
    intro j
    have le' := Multiset.count_le_of_le j sub
    rw [count_model] at le'
    by_cases jl : j∈lengths k
    · rw [if_pos jl,←profile j jl] at le'
      rw [low,Multiset.count_filter_of_pos (p:=fun x => x ≤ k/2) (Finset.mem_Icc.mp jl).2]
      exact le_trans le' (min_le_left _ _)
    · simpa [jl] using le'.trans (show (if j∈lengths k then b j else 0) ≤ (low k m).count j by simp [jl])

end Green87BoundedCycleProfiles

#print axioms Green87BoundedCycleProfiles.lengths
#print axioms Green87BoundedCycleProfiles.model
#print axioms Green87BoundedCycleProfiles.count_model
#print axioms Green87BoundedCycleProfiles.hits_iff
