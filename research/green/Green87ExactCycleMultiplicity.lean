import Green87RemovingCycleLengths
import Green87SpacedCycleExponential

/-! Exact finite mass of a prescribed multiplicity, conditioned on an
event depending only on the other cycle lengths. -/

namespace Green87ExactCycleMultiplicity

open Finset Multiset Green87CycleClassDenominators Green87PermutationPartitionMass
  Green87FinitePartitionLaw Green87RemovingCycleLengths

@[simp] theorem mem_allowed {n : ℕ} {s : n.Partition} {P : Multiset ℕ → Prop} :
    s∈allowed n P ↔ P s.parts := by classical simp [allowed]

theorem weight_insert {m : Multiset ℕ} {j : ℕ} (h : j ∉ m) (b : ℕ) :
    weight (m+replicate b j)=((1/(j:ℝ))^b/(b.factorial:ℝ))*weight m := by
  rw [weight,adjoin h,weight]
  push_cast
  simp [div_eq_mul_inv,mul_comm,mul_left_comm]

theorem finite_exact (d j b : ℕ) (hj : 0 < j) (P : Multiset ℕ → Prop) (indep : Independent j P) :
    law (d+j*b) (fun m => P m ∧ m.count j=b)=
    ((1/(j:ℝ))^b/(b.factorial:ℝ))*law d (fun m => P m ∧ j ∉ m) := by
  classical
  unfold law
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun s _ => insertParts hj b s)
  · intro s hs
    obtain ⟨yes,absent⟩ : P s.parts ∧ j ∉ s.parts := mem_allowed.mp hs
    apply mem_allowed.mpr
    refine ⟨(indep _ _).mpr yes,?_⟩
    simp [insertParts,count_eq_zero_of_notMem absent]
  · intro s hs t ht eq
    apply Nat.Partition.ext
    exact add_right_cancel (congrArg Nat.Partition.parts eq)
  · intro t ht
    obtain ⟨yes,hb⟩ : P t.parts ∧ t.parts.count j=b := mem_allowed.mp ht
    refine ⟨without t hb,mem_allowed.mpr ⟨(after_drop indep _).mp yes,absent j t.parts⟩,?_⟩
    apply Nat.Partition.ext
    change drop j t.parts+replicate b j=t.parts
    simpa [hb] using recover j t.parts
  · intro s hs
    have h : j ∉ s.parts := (mem_allowed.mp hs).2
    exact (weight_insert h b).symm

theorem law_bounds (n : ℕ) (P : Multiset ℕ → Prop) : 0≤law n P ∧ law n P≤1 := by
  classical
  constructor
  · rw [finite_law]
    positivity
  · rw [←total n]
    unfold law
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s _
      simp [allowed]
    · intro s _ _
      unfold weight
      positivity

end Green87ExactCycleMultiplicity

#print axioms Green87ExactCycleMultiplicity.mem_allowed
#print axioms Green87ExactCycleMultiplicity.weight_insert
#print axioms Green87ExactCycleMultiplicity.finite_exact
#print axioms Green87ExactCycleMultiplicity.law_bounds
