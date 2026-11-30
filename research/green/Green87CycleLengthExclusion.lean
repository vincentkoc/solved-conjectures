import Green87ExactCycleMultiplicity
import Green87CauchyCoefficientLimits

/-! Exclusion of one cycle length by multiplying the finite probability
generating series by its reciprocal exponential factor. -/

namespace Green87CycleLengthExclusion

open Finset PowerSeries Filter Topology Green87PermutationPartitionMass Green87FinitePartitionLaw
  Green87RemovingCycleLengths Green87SpacedCycleExponential Green87ExactCycleMultiplicity

noncomputable def gen (P : Multiset ℕ → Prop) : PowerSeries ℝ := PowerSeries.mk (fun n => law n P)

theorem cost_slice {n j u : ℕ} (hj : 0<j) (hu : u≤n) (P : Multiset ℕ → Prop)
    (indep : Independent j P) :
    law n (fun m => P m ∧ j*m.count j=u) =
    (series j hj (1/(j:ℝ))).coeff u * law (n-u) (fun m => P m ∧ j∉m) := by
  classical
  by_cases h : j∣u
  · obtain ⟨b,rfl⟩ := h
    have eq : (fun m : Multiset ℕ => P m ∧ j*m.count j=j*b)=(fun m => P m ∧ m.count j=b) := by
      funext m
      simp [hj.ne']
    rw [eq,coeff_multiple]
    have whole := finite_exact (n-j*b) j b hj P indep
    rwa [Nat.sub_add_cancel hu] at whole
  · rw [coeff_off hj _ h,zero_mul]
    have empty : allowed n (fun m => P m ∧ j*m.count j=u)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact h ⟨_,(mem_allowed.mp hs).2.symm⟩
    simp [law,empty]

theorem positive_factor (j : ℕ) (hj : 0 < j) (P : Multiset ℕ → Prop) (indep : Independent j P) :
    gen P=series j hj (1/(j:ℝ))*gen (fun m => P m ∧ j∉m) := by
  classical
  ext n
  rw [gen,coeff_mk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have maps (s : n.Partition) (_ : s ∈ allowed n P) : j*s.parts.count j∈range (n+1) :=
    mem_range_succ_iff.mpr (count_cost s j)
  calc
    law n P=∑ u∈range (n+1), law n (fun m => P m ∧ j*m.count j=u) := by
      unfold law
      simpa [allowed,Finset.filter_filter] using
        (Finset.sum_fiberwise_of_maps_to maps (fun s => weight s.parts)).symm
    _ = _ := sum_congr rfl (fun u hu => by simpa [gen] using cost_slice hj (mem_range_succ_iff.mp hu) P indep)

theorem negative_factor (j : ℕ) (hj : 0 < j) (P : Multiset ℕ → Prop) (indep : Independent j P) :
    gen (fun m => P m ∧ j∉m)=series j hj (-(1/(j:ℝ)))*gen P := by
  conv_rhs => rw [positive_factor j hj P indep,←mul_assoc,inverse,one_mul]

theorem limit_absent {P : Multiset ℕ → Prop} {L : ℝ} (lim : Tendsto (fun n => law n P) atTop (𝓝 L))
    {j : ℕ} (hj : 0<j) (indep : Independent j P) :
    Tendsto (fun n => law n (fun m => P m ∧ j∉m)) atTop (𝓝 (Real.exp (-(1/(j:ℝ)))*L)) := by
  have bounds (n : ℕ) : |(gen P).coeff n| ≤ 1 := by
    simpa [gen,abs_of_nonneg (law_bounds n P).1] using (law_bounds n P).2
  have coefflim : Tendsto (fun n => (gen P).coeff n) atTop (𝓝 L) := by simpa [gen] using lim
  have transfer := Green87CauchyCoefficientLimits.transfer _ _ (hasSum j hj (-(1/(j:ℝ)))) bounds coefflim
  rw [←negative_factor j hj P indep] at transfer
  simpa [gen] using transfer

end Green87CycleLengthExclusion

#print axioms Green87CycleLengthExclusion.gen
#print axioms Green87CycleLengthExclusion.cost_slice
#print axioms Green87CycleLengthExclusion.positive_factor
#print axioms Green87CycleLengthExclusion.negative_factor
#print axioms Green87CycleLengthExclusion.limit_absent
