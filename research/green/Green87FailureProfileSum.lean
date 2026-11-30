import Green87ConditionedHighLengths

/-! The literal finite failure probability is a sum over disjoint low
profiles, each with zero counts at the forbidden high lengths. -/

namespace Green87FailureProfileSum

open Finset Green87HarmonicDegreeObstruction Green87SingleLargeCycle Green87BoundedCycleProfiles
  Green87ConditionedHighLengths Green87FinitePartitionLaw Green87PermutationPartitionMass

noncomputable def good (k : ℕ) : Finset (Profile k) :=
  open Classical in univ.filter (fun b => ¬Hits (model k (value b)) k)

theorem mem_good {k : ℕ} {b : Profile k} : b∈good k ↔ ¬Hits (model k (value b)) k := by
  classical simp [good]

def event {k : ℕ} (b : Profile k) (m : Multiset ℕ) : Prop := observe k m=b ∧ ∀ j∈forbidden b,j∉m

theorem missing (n k : ℕ) : 1-Green87.i n k=law n (fun m => ¬Hits m k) := by
  classical
  rw [probability,←total n]
  unfold law
  have eq : allowed n (fun _ => True)=univ := by ext s; simp [allowed]
  rw [eq,←Finset.sum_filter_add_sum_filter_not (s:=univ) (fun s : n.Partition => Hits s.parts k)
    (fun s => weight s.parts)]
  have eq1 : univ.filter (fun s : n.Partition => Hits s.parts k) =
      allowed n (fun m => ∃ T ≤ m, T.sum=k) := by
        ext s
        simp only [mem_filter,mem_univ,true_and,Green87ExactCycleMultiplicity.mem_allowed]
        rfl
  have eq2 : univ.filter (fun s : n.Partition => ¬Hits s.parts k)=allowed n (fun m => ¬Hits m k) := by
    ext s; simp [allowed]
  rw [eq1,eq2]; ring

set_option maxHeartbeats 900000 in
theorem finite_sum (n k : ℕ) :
    1-Green87.i n k=∑ b∈good k,law n (event b) := by
  classical
  rw [missing]
  let S := allowed n (fun m => ¬Hits m k)
  have pos (s : n.Partition) : 0∉s.parts := fun h => by have := s.parts_pos h; omega
  have maps (s : n.Partition) (hs : s∈S) : observe k s.parts∈good k := by
    apply mem_good.mpr
    exact ((failure (k:=k) (pos s) (observe k s.parts) rfl).mp (Green87ExactCycleMultiplicity.mem_allowed.mp hs)).1
  have split := (sum_fiberwise_of_maps_to maps (fun s => weight s.parts)).symm
  unfold law
  change (∑ s∈S, weight s.parts)=_
  rw [split]
  apply sum_congr rfl
  intro b hb
  apply congrArg (fun S : Finset n.Partition => ∑ s∈S,weight s.parts)
  ext s
  change (s∈S.filter (fun t => observe k t.parts=b)) ↔ _
  simp only [S,mem_filter,Green87ExactCycleMultiplicity.mem_allowed,event]
  constructor
  · rintro ⟨fail,eq⟩
    exact ⟨eq,((failure (pos s) b eq).mp fail).2⟩
  · rintro ⟨eq,forbid⟩
    exact ⟨(failure (pos s) b eq).mpr ⟨mem_good.mp hb,forbid⟩,eq⟩

end Green87FailureProfileSum

#print axioms Green87FailureProfileSum.good
#print axioms Green87FailureProfileSum.mem_good
#print axioms Green87FailureProfileSum.event
#print axioms Green87FailureProfileSum.missing
#print axioms Green87FailureProfileSum.finite_sum
