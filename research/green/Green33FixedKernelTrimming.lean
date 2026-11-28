import Green33KernelSingletons
import Green33TranslateOverlap

/-! Uniform removal of quotient collisions for fixed kernel order. -/
open Finset Filter Green33TranslateOverlap Green33TailEnergy
open scoped Pointwise Topology
namespace Green33KernelLaw

theorem trim_limit {ι : Type*} {l : Filter ι} (n m : ι → ℕ+) (T : ∀ i, Finset (ZMod (n i)))
    (π : ∀ i, ZMod (n i) →+ ZMod (m i)) (K : ℕ)
    (degree : ∀ i, Fintype.card (π i).ker ≤ K)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i => (((T i) \ singleCore (π i) (T i)).card : ℝ)/Real.sqrt (n i)) l (𝓝 0) := by
  have h := (vanishing_max_difference n T grow crit dense).const_mul (K : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero (fun i => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) _ h
  intro i
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have cap (d : (π i).ker) (ne : d ≠ 0) : diffReps (T i) (d : ZMod (n i)) ≤ maxDifference (T i) := by
    apply Finset.le_sup (f := fun t => diffReps (T i) t)
    exact mem_erase.mpr ⟨fun h => ne (Subtype.ext h),mem_univ _⟩
  exact_mod_cast (discarded_bound (π i) (T i) _ cap).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (degree i)))
#print axioms trim_limit
end Green33KernelLaw
