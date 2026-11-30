import Green51SliceRepresentationMass

/-! # Simultaneous concentration of all popular layer sizes -/

open scoped Pointwise

open Finset Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

noncomputable def all_failures (n s : ℕ) (τ : ℝ) : Finset (Finset (Cube n)) :=
  (slice n s).filter fun A => ∃ h : ℕ, τ≤|(punctured_layer A h:ℝ)-layer_mean n s h|

theorem finite_bound {n s H : ℕ} (room : s≤Fintype.card (Cube n)) {τ : ℝ} (pos : 0<τ)
    (budget : (s:ℝ)^2≤τ*H) :
    ((all_failures n s τ).card:ℝ)/(slice n s).card≤
      (H+1:ℕ)*((s:ℝ)*((s-1:ℕ):ℝ)^2/τ^2) := by
  classical
  have sub : all_failures n s τ⊆(range (H+1)).biUnion (fun h => single_failures n s h τ) := by
    intro A hA
    obtain ⟨mem,h,bad⟩ := mem_filter.mp hA
    have early : h≤H := le_of_not_gt (fun late => (not_lt_of_ge bad) (late_threshold room A mem pos budget late))
    exact mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_of_le early),mem_filter.mpr ⟨mem,bad⟩⟩
  have count := (card_le_card sub).trans (card_biUnion_le ..)
  have cast : ((all_failures n s τ).card:ℝ)≤∑ h∈range (H+1),((single_failures n s h τ).card:ℝ) := by
    exact_mod_cast count
  calc _ ≤ (∑ h∈range (H+1),((single_failures n s h τ).card:ℝ))/(slice n s).card :=
             div_le_div_of_nonneg_right cast (by positivity)
       _ = ∑ h∈range (H+1),((single_failures n s h τ).card:ℝ)/(slice n s).card := sum_div ..
       _ ≤ ∑ _h∈range (H+1),(s:ℝ)*((s-1:ℕ):ℝ)^2/τ^2 := sum_le_sum (fun h _ => single_bound room h τ pos)
       _ = _ := by simp

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.all_failures
#print axioms Green51UniformSliceConcentration.finite_bound
