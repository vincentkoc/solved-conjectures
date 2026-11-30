import Green87FinitePartitionLaw

/-! Removing all parts of a prescribed length and adjoining them again
gives inverse operations on integer partitions. -/

namespace Green87RemovingCycleLengths

open Multiset

def drop (j : ℕ) (m : Multiset ℕ) : Multiset ℕ := m.filter (· ≠ j)

theorem absent (j : ℕ) (m : Multiset ℕ) : j ∉ drop j m := by simp [drop]

theorem recover (j : ℕ) (m : Multiset ℕ) :
    drop j m + replicate (m.count j) j=m := by
  rw [drop,←Multiset.filter_eq' m j]
  simpa only [not_not] using Multiset.filter_add_not (fun a => a≠j) m

theorem same {j : ℕ} {m : Multiset ℕ} (h : j ∉ m) : drop j m=m :=
  Multiset.filter_eq_self.mpr (fun x hx eq => h (eq ▸ hx))

theorem strip {j : ℕ} {m : Multiset ℕ} (h : j ∉ m) (b : ℕ) :
    drop j (m+replicate b j)=m := by
  have split := recover j (m+replicate b j)
  simp only [count_add,count_eq_zero_of_notMem h,count_replicate_self,zero_add] at split
  exact add_right_cancel split

theorem sum_drop (j : ℕ) (m : Multiset ℕ) :
    (drop j m).sum+j*(m.count j)=m.sum := by
  simpa [Multiset.sum_replicate,Nat.mul_comm] using congrArg Multiset.sum (recover j m)

theorem count_cost {n : ℕ} (s : n.Partition) (j : ℕ) : j*s.parts.count j ≤ n := by
  have h := sum_drop j s.parts
  rw [s.parts_sum] at h
  omega

def without {d j b : ℕ} (s : (d+j*b).Partition) (hb : s.parts.count j=b) : d.Partition where
  parts := drop j s.parts
  parts_pos hx := s.parts_pos (Multiset.mem_filter.mp hx).1
  parts_sum := by
    have sums := sum_drop j s.parts
    rw [hb,s.parts_sum] at sums
    omega

def insertParts {d j : ℕ} (hj : 0 < j) (b : ℕ) (s : d.Partition) : (d+j*b).Partition where
  parts := s.parts + replicate b j
  parts_pos hx := by
    rcases mem_add.mp hx with h|h
    · exact s.parts_pos h
    · simpa [eq_of_mem_replicate h] using hj
  parts_sum := by simp [Multiset.sum_replicate,s.parts_sum,Nat.mul_comm]

/-- A predicate unaffected by any multiplicity of a new length. -/
def Independent (j : ℕ) (P : Multiset ℕ → Prop) : Prop :=
  ∀ m b, P (m+replicate b j) ↔ P m

theorem after_drop {j : ℕ} {P : Multiset ℕ → Prop} (indep : Independent j P) (m : Multiset ℕ) :
    P m ↔ P (drop j m) := by
  conv_lhs => rw [←recover j m]
  exact indep _ _

end Green87RemovingCycleLengths

#print axioms Green87RemovingCycleLengths.drop
#print axioms Green87RemovingCycleLengths.absent
#print axioms Green87RemovingCycleLengths.recover
#print axioms Green87RemovingCycleLengths.same
#print axioms Green87RemovingCycleLengths.strip
#print axioms Green87RemovingCycleLengths.sum_drop
#print axioms Green87RemovingCycleLengths.count_cost
#print axioms Green87RemovingCycleLengths.without
#print axioms Green87RemovingCycleLengths.insertParts
#print axioms Green87RemovingCycleLengths.Independent
#print axioms Green87RemovingCycleLengths.after_drop
