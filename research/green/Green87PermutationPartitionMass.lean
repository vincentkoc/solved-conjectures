import Green87CycleClassDenominators

/-! The permutation class of a full integer partition has probability equal
to the reciprocal of its classical cycle denominator. -/

namespace Green87PermutationPartitionMass

open Finset Equiv Multiset Green87CycleClassDenominators

theorem split_ones {n : ℕ} (shape : n.Partition) :
    let t := shape.parts.filter (2 ≤ ·)
    shape.parts=t+replicate (n-t.sum) 1 := by
  dsimp only
  let m := shape.parts
  let t := m.filter (2 ≤ ·)
  have eq : m=t+replicate (m.count 1) 1 := by
    ext j
    by_cases one : j=1
    · subst j
      simp [t,Multiset.count_filter]
    · have h : m.count j=0 ∨ 2≤j := by
        by_cases z : j∈m
        · have hpos := shape.parts_pos z
          omega
        · exact Or.inl (Multiset.count_eq_zero_of_notMem z)
      rw [Multiset.count_add,Multiset.count_replicate]
      simp only [Ne.symm one,if_false,add_zero]
      change m.count j=(m.filter (2 ≤ ·)).count j
      by_cases hj : 2≤j
      · rw [Multiset.count_filter_of_pos hj]
      · rw [Multiset.count_filter_of_neg hj]
        exact h.resolve_right hj
  have sums := congrArg Multiset.sum eq
  have hs : m.sum=n := shape.parts_sum
  rw [Multiset.sum_add,Multiset.sum_replicate] at sums
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at sums
  change m=t+replicate (n-t.sum) 1
  rwa [show n-t.sum=m.count 1 by omega]

theorem cycle_criterion {n : ℕ} (σ : Perm (Fin n)) (shape : n.Partition) :
    σ.partition.parts=shape.parts ↔ σ.cycleType=shape.parts.filter (2 ≤ ·) := by
  constructor
  · intro eq
    rw [←eq,Perm.filter_parts_partition_eq_cycleType]
  · intro eq
    rw [Perm.parts_partition,←σ.sum_cycleType,eq,Fintype.card_fin]
    exact (split_ones shape).symm

noncomputable def classSize {n : ℕ} (shape : n.Partition) : ℕ :=
  (univ.filter fun σ : Perm (Fin n) => σ.partition.parts=shape.parts).card

theorem class_mul {n : ℕ} (shape : n.Partition) :
    classSize shape * denom shape.parts = n.factorial := by
  classical
  let t := shape.parts.filter (2 ≤ ·)
  have large : ∀ j ∈ t, 2≤j := fun _ h => (Multiset.mem_filter.mp h).2
  have sub : t.sum ≤ n := by
    have sums := congrArg Multiset.sum (split_ones shape)
    rw [shape.parts_sum,Multiset.sum_add] at sums
    change n=t.sum+_ at sums
    omega
  have absent : 1∉t := fun h => by have := large _ h; omega
  have size : classSize shape=(univ.filter fun σ : Perm (Fin n) => σ.cycleType=t).card := by
    unfold classSize
    congr 1
    apply Finset.filter_congr
    intro σ _
    exact cycle_criterion σ shape
  have hd : denom shape.parts = (n-t.sum).factorial * t.prod *
      (∏ j ∈ t.toFinset,(t.count j).factorial) := by
    conv_lhs => rw [split_ones shape]
    change denom (t+replicate (n-t.sum) 1)=_
    rw [adjoin absent]
    simp only [denom,one_pow,one_mul]
    ring
  rw [size,hd]
  have eq := Perm.card_of_cycleType_mul_eq (Fin n) t
  rw [Fintype.card_fin,if_pos ⟨sub,large⟩] at eq
  exact eq

noncomputable def weight (m : Multiset ℕ) : ℝ := (denom m:ℝ)⁻¹

theorem mass {n : ℕ} (shape : n.Partition) :
    (classSize shape:ℝ)/(n.factorial:ℝ)=weight shape.parts := by
  have pos := positive (m:=shape.parts) (fun _ h => shape.parts_pos h)
  have eq : (classSize shape:ℝ)*(denom shape.parts:ℝ)=(n.factorial:ℝ) := by exact_mod_cast class_mul shape
  unfold weight
  field_simp
  nlinarith

end Green87PermutationPartitionMass

#print axioms Green87PermutationPartitionMass.split_ones
#print axioms Green87PermutationPartitionMass.cycle_criterion
#print axioms Green87PermutationPartitionMass.classSize
#print axioms Green87PermutationPartitionMass.class_mul
#print axioms Green87PermutationPartitionMass.weight
#print axioms Green87PermutationPartitionMass.mass
