import Green87CappedMultiplicityLimits

/-! Finite-dimensional independent Poisson limits for arbitrary capped
cycle-count cells of a uniform permutation. -/

namespace Green87FiniteCycleJointLaw

open Finset Filter Topology Green87FinitePartitionLaw Green87RemovingCycleLengths
  Green87CappedCyclePolynomials Green87CappedMultiplicityLimits

def row (I : Finset ℕ) (cap b : ℕ → ℕ) (m : Multiset ℕ) : Prop :=
  ∀ i∈I, min (m.count i) (cap i)=b i

theorem independent_row {I : Finset ℕ} {j : ℕ} (outside : j∉I) (cap b : ℕ → ℕ) :
    Independent j (row I cap b) := by
  intro m a
  have counts (i) (hi : i∈I) : (m+Multiset.replicate a j).count i=m.count i := by
    have ne : j≠i := fun eq => outside (eq ▸ hi)
    simp [Multiset.count_replicate,ne]
  constructor
  · intro h i hi
    simpa [counts i hi] using h i hi
  · intro h i hi
    simpa [counts i hi] using h i hi

theorem joint_limit (I : Finset ℕ) (cap b : ℕ → ℕ) (pos : ∀ i∈I, 0 < i)
    (hc : ∀ i∈I, b i ≤ cap i) :
    Tendsto (fun n => law n (row I cap b)) atTop (𝓝 (∏ i∈I,cell i (cap i) (b i))) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have eq : row ∅ cap b=(fun _ => True) := by funext m; simp [row]
    simp [eq,total,tendsto_const_nhds]
  | @insert j I hj ih =>
    have eq : row (insert j I) cap b=(fun m => row I cap b m ∧ min (m.count j) (cap j)=b j) := by
      funext m
      simp [row,and_comm]
    rw [eq,prod_insert hj]
    exact capped_limit (ih (fun i hi => pos i (mem_insert_of_mem hi))
      (fun i hi => hc i (mem_insert_of_mem hi))) (pos j (mem_insert_self _ _))
      (independent_row hj cap b) (hc j (mem_insert_self _ _))

end Green87FiniteCycleJointLaw

#print axioms Green87FiniteCycleJointLaw.row
#print axioms Green87FiniteCycleJointLaw.independent_row
#print axioms Green87FiniteCycleJointLaw.joint_limit
