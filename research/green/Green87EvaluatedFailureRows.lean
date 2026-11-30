import Green87FailureProfileSum
import Green87ProfilePolynomialDegrees

/-! Exact polynomial for the limiting probability of a single failing
low profile, in any common period divisible by 1 through k. -/

namespace Green87EvaluatedFailureRows

open Finset Filter Topology Polynomial Green87FinitePartitionLaw Green87BoundedCycleProfiles
  Green87ConditionedHighLengths Green87FailureProfileSum Green87FiniteCycleJointLaw
  Green87CappedCyclePolynomials Green87ProfilePolynomialDegrees Green87PrimePowerProbabilitySeparation

theorem limit_row {k L : ℕ} (hL : 0 < L) (divs : ∀ i, 0 < i → i ≤ k → i ∣ L)
    (b : Profile k) :
    Tendsto (fun n => law n (event b)) atTop
      (𝓝 (aeval (argument L) (rowPoly L k (lengths k) (forbidden b) (value b)))) := by
  classical
  let I := lengths k
  let J := forbidden b
  let cap (i : ℕ) := if i∈I then k else 1
  let chosen (i : ℕ) := if i∈I then value b i else 0
  have far {i} (hi : i∈J) : i∉I := fun lo => Finset.disjoint_left.mp (Green87ConditionedHighLengths.disjoint b) lo hi
  have event_eq : event b = row (I∪J) cap chosen := by
    funext m
    apply propext
    rw [event,observed]
    constructor
    · rintro ⟨low,high⟩ i hi
      rcases mem_union.mp hi with hi|hi
      · simpa [cap,chosen,hi] using low i hi
      · have zero := Multiset.count_eq_zero_of_notMem (high i hi)
        simp [cap,chosen,far hi,zero]
    · intro h
      constructor
      · intro i hi
        simpa [cap,chosen,show i∈I from hi] using h i (mem_union_left _ hi)
      · intro i hi
        have eq := h i (mem_union_right _ hi)
        simp [cap,chosen,far hi] at eq
        simpa using eq
  have positive (i) (hi : i∈I∪J) : 0 < i := by
    rcases mem_union.mp hi with h|h
    · exact (mem_Icc.mp h).1
    · have := (mem_forbidden.mp h).1.1; omega
  have bounds (i) (_ : i∈I∪J) : chosen i ≤ cap i := by
    by_cases hi : i∈I
    · simpa [cap,chosen,hi,value,show i∈lengths k from hi] using (Nat.le_of_lt_succ (b ⟨i,hi⟩).isLt)
    · simp [cap,chosen,hi]
  rw [event_eq]
  have eq : (∏ i∈I∪J, cell i (cap i) (chosen i)) =
      aeval (argument L) (rowPoly L k I J (value b)) := by
    rw [prod_union (Green87ConditionedHighLengths.disjoint b),rowPoly,map_mul,map_prod,map_pow,aeval_X]
    congr 1
    · apply prod_congr rfl
      intro i hi
      have lo := mem_Icc.mp (show i∈lengths k from hi)
      rw [cell_eval hL lo.1 (divs i lo.1 (by omega))]
      simp [cap,chosen,I,hi]
    · rw [←Finset.prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro i hi
      have pos := positive i (mem_union_right _ hi)
      rw [base_div hL pos (divs _ pos (mem_forbidden.mp hi).1.2)]
      simp [cell,cap,chosen,far hi,atom,coefficient]
  exact eq ▸ joint_limit (I∪J) cap chosen positive bounds

end Green87EvaluatedFailureRows

#print axioms Green87EvaluatedFailureRows.limit_row
