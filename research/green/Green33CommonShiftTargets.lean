import Green33MeanFullCells

open Finset Filter Green33LayerSlides Green33KernelLaw Green33SlideFloor Green33SlideConcentration
open scoped Topology Pointwise
namespace Green33RobustKernel
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

/-- The same physical targets survive every possible choice of layer shifts. -/
def commonTargets (π : H →+ ZMod m) (T : Finset H) : Finset H :=
  univ.filter fun y => ∀ h, y ∈ displaced π T h+displaced π T h

theorem common_target_bounds (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) :
    ((viableRows π T).card : ℝ)/(m : ℝ) ≤ (commonTargets π T).card/(Fintype.card H : ℝ) ∧
    (commonTargets π T).card/(Fintype.card H : ℝ) ≤ meanCoverage π T := by
  let V := viableRows π T
  let S := commonTargets π T
  have proj := expect_projection π onto (fun c => if c ∈ V then (1 : ℝ) else 0)
  have v (y : H) : (if π y ∈ V then (1 : ℝ) else 0) ≤ (if y ∈ S then 1 else 0) := by
    by_cases h : π y ∈ V
    · have hit : y ∈ S := mem_filter.mpr ⟨mem_univ _,viable_always_hits π T y h⟩
      simp [h,hit]
    · simp [h]; split <;> norm_num
  constructor
  · have b := expect_le_expect (s:=univ) (fun y _ => v y)
    rw [proj] at b
    simpa only [expect_eq_sum_div_card,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card] using b
  · rw [←mean_expect]
    apply le_expect univ_nonempty
    intro h _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (show S ⊆ displaced π T h+displaced π T h from fun _ hy => (mem_filter.mp hy).2 h)
#print axioms common_target_bounds

/-- With bounded kernel order and square-root size, near-full mean
coverage forces one common set of density tending to one across all shifts. -/
theorem mean_full_iff_common {ι : Type*} {l : Filter ι} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (m : ι → ℕ+) (π : ∀ i, H i →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i))
    (T : ∀ i, Finset (H i)) (K : ℕ) (degree : ∀ᶠ i in l, Fintype.card (π i).ker ≤ K)
    (grow : Tendsto (fun i => (m i).val) l atTop) (C : ℝ)
    (budget : ∀ᶠ i in l, ((T i).card : ℝ)/Real.sqrt (m i) ≤ C) :
    Tendsto (fun i => meanCoverage (π i) (T i)) l (𝓝 1) ↔
      Tendsto (fun i => ((commonTargets (π i) (T i)).card : ℝ)/Fintype.card (H i)) l (𝓝 1) := by
  have sandwich (i : ι) := common_target_bounds (π i) (onto i) (T i)
  constructor
  · intro full
    have v := (mean_full_iff_viable m π onto T K degree grow C budget).mp full
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le v full (fun i => (sandwich i).1) (fun i => (sandwich i).2)
  · intro common
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le common tendsto_const_nhds
      (fun i => (sandwich i).2) (fun i => mean_le_one _ _)
#print axioms mean_full_iff_common
end Green33RobustKernel
