import Green87RemovingCycleLengths

/-! If all small remainders are represented, a saturated multiplicity
forces a representation of the target. This prevents cancellation at the
largest harmonic exponent of the limiting failure probability. -/

namespace Green87HarmonicDegreeObstruction

open Multiset Green87RemovingCycleLengths

def Hits (m : Multiset ℕ) (n : ℕ) : Prop := ∃ t ≤ m, t.sum=n

theorem zero (m : Multiset ℕ) : Hits m 0 := ⟨0,zero_le _,sum_zero⟩

theorem sat_hits {m : Multiset ℕ} {j k : ℕ} (hj : 0<j) (sat : k/j ≤ m.count j)
    (remainder : Hits m (k%j)) : Hits m k := by
  obtain ⟨t,sub,sz⟩ := remainder
  have absent : j ∉ t := by
    intro h
    have hi := Multiset.le_sum_of_mem h
    rw [sz] at hi
    exact (Nat.mod_lt k hj).not_ge hi
  refine ⟨t+replicate (k/j) j,Multiset.le_iff_count.mpr ?_,?_⟩
  · intro v
    by_cases eq : v=j
    · subst v
      simpa [Multiset.count_eq_zero_of_notMem absent] using sat
    · simpa [Multiset.count_replicate,Ne.symm eq] using Multiset.count_le_of_le v sub
  · rw [sum_add,sz,sum_replicate,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm (k/j),Nat.mod_add_div]

theorem unsaturated {m : Multiset ℕ} {k : ℕ} (fail : ¬Hits m k)
    (allHigh : ∀ j, k/2 < j → j ≤ k → Hits m (k-j)) {j : ℕ}
    (pos : 0<j) (lo : j ≤ k/2) : m.count j < k/j := by
  by_contra! sat
  have lt := Nat.mod_lt k pos
  have high : k/2 < k-k%j := by omega
  apply fail (sat_hits pos sat ?_)
  have rem := allHigh (k-k%j) high (Nat.sub_le _ _)
  simpa [Nat.sub_sub_self (by omega : k%j≤k)] using rem

theorem ones_witness {k : ℕ} (hk : 0 < k) : ¬Hits (replicate (k-1) 1) k ∧
    (∀ j, k/2 < j → j ≤ k → Hits (replicate (k-1) 1) (k-j)) := by
  constructor
  · rintro ⟨t,sub,sz⟩
    obtain ⟨r,hr,eq⟩ := Multiset.le_replicate_iff.mp sub
    subst t
    simp [sum_replicate] at sz
    omega
  · intro j high hj
    refine ⟨replicate (k-j) 1,(Multiset.replicate_le_replicate _).mpr (by omega),?_⟩
    simp [sum_replicate]

end Green87HarmonicDegreeObstruction

#print axioms Green87HarmonicDegreeObstruction.Hits
#print axioms Green87HarmonicDegreeObstruction.zero
#print axioms Green87HarmonicDegreeObstruction.sat_hits
#print axioms Green87HarmonicDegreeObstruction.unsaturated
#print axioms Green87HarmonicDegreeObstruction.ones_witness
