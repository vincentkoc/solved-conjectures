import Green87CycleLengthExclusion
import Green87CappedCyclePolynomials

/-! The joint limiting mass of an existing event and one capped cycle
count, including the entire saturated last cell. -/

namespace Green87CappedMultiplicityLimits

open Finset Filter Topology Green87FinitePartitionLaw Green87RemovingCycleLengths
  Green87ExactCycleMultiplicity Green87CycleLengthExclusion Green87CappedCyclePolynomials

theorem exact_limit {P : Multiset ℕ → Prop} {L : ℝ} (lim : Tendsto (fun n => law n P) atTop (𝓝 L))
    {j : ℕ} (hj : 0<j) (indep : Independent j P) (b : ℕ) :
    Tendsto (fun n => law n (fun m => P m ∧ m.count j=b)) atTop (𝓝 (atom j b*L)) := by
  apply (tendsto_add_atTop_iff_nat (j*b)).mp
  simp only [finite_exact _ _ _ hj P indep]
  have tr := (limit_absent lim hj indep).const_mul (((1:ℝ)/j)^b/(b.factorial:ℝ))
  convert! tr using 2
  unfold atom coefficient Green87PrimePowerProbabilitySeparation.argument
  push_cast
  ring

theorem partition_at_cap (n j cap : ℕ) (P : Multiset ℕ → Prop) :
    law n P=(∑ b∈range cap, law n (fun m => P m ∧ m.count j=b))+
      law n (fun m => P m ∧ cap ≤ m.count j) := by
  classical
  have maps (s : n.Partition) (_ : s∈allowed n P) : min (s.parts.count j) cap∈range (cap+1) :=
    mem_range_succ_iff.mpr (min_le_right _ _)
  have split := (sum_fiberwise_of_maps_to maps (fun s => Green87PermutationPartitionMass.weight s.parts)).symm
  rw [sum_range_succ] at split
  unfold law
  rw [split]
  congr 1
  · apply sum_congr rfl
    intro b hb
    congr 1
    ext s
    simp only [mem_filter,mem_allowed]
    have lt := mem_range.mp hb
    constructor <;> rintro ⟨yes,h⟩ <;> exact ⟨yes,by omega⟩
  · congr 1
    ext s
    simp only [mem_filter,mem_allowed]
    constructor <;> rintro ⟨yes,h⟩ <;> exact ⟨yes,by omega⟩

theorem capped_limit {P : Multiset ℕ → Prop} {L : ℝ} (lim : Tendsto (fun n => law n P) atTop (𝓝 L))
    {j : ℕ} (hj : 0<j) (indep : Independent j P) {cap b : ℕ} (hb : b≤cap) :
    Tendsto (fun n => law n (fun m => P m ∧ min (m.count j) cap=b)) atTop (𝓝 (cell j cap b*L)) := by
  by_cases eq : b=cap
  · subst b
    have part (n : ℕ) : law n (fun m => P m ∧ min (m.count j) cap=cap)=law n P-
        ∑ b∈range cap, law n (fun m => P m ∧ m.count j=b) := by
      have same : (fun m : Multiset ℕ => P m ∧ min (m.count j) cap=cap)=
          (fun m => P m ∧ cap ≤ m.count j) := by funext m; simp
      rw [same,partition_at_cap n j cap P]; ring
    simp only [part,cell,ite_true,sub_mul,one_mul,Finset.sum_mul]
    exact lim.sub (tendsto_finsetSum _ (fun b _ => exact_limit lim hj indep b))
  · have same : (fun m : Multiset ℕ => P m ∧ min (m.count j) cap=b)=
          (fun m => P m ∧ m.count j=b) := by
      funext m
      apply propext
      constructor <;> rintro ⟨p,h⟩ <;> exact ⟨p,by omega⟩
    simpa only [same,cell,if_neg eq] using exact_limit lim hj indep b

end Green87CappedMultiplicityLimits

#print axioms Green87CappedMultiplicityLimits.exact_limit
#print axioms Green87CappedMultiplicityLimits.partition_at_cap
#print axioms Green87CappedMultiplicityLimits.capped_limit
