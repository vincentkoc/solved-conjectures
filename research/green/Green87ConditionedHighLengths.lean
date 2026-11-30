import Green87BoundedCycleProfiles
import Green87FiniteCycleJointLaw

/-! Finite profiles for short cycles. After fixing such a profile, each
long cycle is either forbidden or unrestricted. -/

namespace Green87ConditionedHighLengths

open Finset Green87BoundedCycleProfiles Green87HarmonicDegreeObstruction Green87SingleLargeCycle

abbrev Profile (k : ℕ) := (lengths k) → Fin (k+1)

def value {k : ℕ} (b : Profile k) (j : ℕ) : ℕ :=
  if hj : j∈lengths k then (b ⟨j,hj⟩).val else 0

def observe (k : ℕ) (m : Multiset ℕ) : Profile k := fun j =>
  ⟨min (m.count j.val) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem observed {k : ℕ} (m : Multiset ℕ) (b : Profile k) :
    observe k m=b ↔ ∀ j∈lengths k, min (m.count j) k=value b j := by
  constructor
  · rintro rfl j hj
    simp [value,hj,observe]
  · intro h
    funext j
    apply Fin.ext
    simpa [observe,value,j.prop] using h j.val j.prop

def high (k : ℕ) : Finset ℕ := Ioc (k/2) k

noncomputable def forbidden {k : ℕ} (b : Profile k) : Finset ℕ :=
  open Classical in (high k).filter (fun j => Hits (model k (value b)) (k-j))

@[simp] theorem mem_forbidden {k j : ℕ} {b : Profile k} :
    j∈forbidden b ↔ (k/2 < j ∧ j ≤ k) ∧ Hits (model k (value b)) (k-j) := by
  classical simp [forbidden,high]

theorem failure {k : ℕ} {m : Multiset ℕ} (pos : 0∉m) (b : Profile k) (eq : observe k m=b) :
    ¬Hits m k ↔ ¬Hits (model k (value b)) k ∧ ∀ j∈forbidden b, j∉m := by
  have prof := (observed m b).mp eq
  have eqhit (q) (hq : q ≤ k) := hits_iff hq pos (value b) prof
  rw [split,eqhit k le_rfl,not_or]
  apply and_congr_right
  intro _
  constructor
  · intro no j hj hmem
    obtain ⟨⟨large,small⟩,hit⟩ := mem_forbidden.mp hj
    exact no ⟨j,large,small,hmem,(eqhit (k-j) (Nat.sub_le _ _)).mpr hit⟩
  · rintro no ⟨j,large,small,hm,hit⟩
    exact no j (mem_forbidden.mpr ⟨⟨large,small⟩,(eqhit _ (Nat.sub_le _ _)).mp hit⟩) hm

theorem disjoint {k : ℕ} (b : Profile k) : Disjoint (lengths k) (forbidden b) := by
  apply Finset.disjoint_left.mpr
  intro j lo hi
  exact (not_le.mpr (mem_forbidden.mp hi).1.1) (mem_Icc.mp lo).2

theorem subset_high {k : ℕ} (b : Profile k) : forbidden b ⊆ high k :=
  fun _ h => mem_Ioc.mpr (mem_forbidden.mp h).1

end Green87ConditionedHighLengths

#print axioms Green87ConditionedHighLengths.Profile
#print axioms Green87ConditionedHighLengths.value
#print axioms Green87ConditionedHighLengths.observe
#print axioms Green87ConditionedHighLengths.observed
#print axioms Green87ConditionedHighLengths.high
#print axioms Green87ConditionedHighLengths.forbidden
#print axioms Green87ConditionedHighLengths.failure
#print axioms Green87ConditionedHighLengths.disjoint
#print axioms Green87ConditionedHighLengths.subset_high
#print axioms Green87ConditionedHighLengths.mem_forbidden
