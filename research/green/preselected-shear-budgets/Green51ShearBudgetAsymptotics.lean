import Green51OfflineShearBudgetWindow

/-! # An asymptotically exact generator budget -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51ShearLibraries

noncomputable def margin (x : ℝ) : ℝ := if 0<x then x^(3/4:ℝ) else 1

theorem margin_pos (x : ℝ) : 0 < margin x := by
  unfold margin
  split_ifs with h
  · exact Real.rpow_pos_of_pos h _
  · norm_num

theorem margin_limits {μ : ℕ → ℝ} (grow : Tendsto μ atTop atTop) :
    Tendsto (fun i => margin (μ i)) atTop atTop ∧
    Tendsto (fun i => μ i/(margin (μ i))^2) atTop (𝓝 0) ∧
    Tendsto (fun i => margin (μ i)/μ i) atTop (𝓝 0) := by
  have pos := grow.eventually_gt_atTop 0
  refine ⟨((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp grow).congr' ?_,
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp grow).congr' ?_,
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp grow).congr' ?_⟩
  · filter_upwards [pos] with i hi
    simp [margin,hi]
  · filter_upwards [pos] with i hi
    change (μ i)^(-(1/2):ℝ)=μ i/(margin (μ i))^2
    rw [show (-(1/2):ℝ)=1-(3/4)*2 by norm_num,Real.rpow_sub hi,Real.rpow_one,
      Real.rpow_mul hi.le,Real.rpow_two,margin,if_pos hi]
  · filter_upwards [pos] with i hi
    change (μ i)^(-(1/4):ℝ)=margin (μ i)/μ i
    rw [show (-(1/4):ℝ)=3/4-1 by norm_num,Real.rpow_sub_one hi.ne',margin,if_pos hi]

theorem asymptotic_budget {μ : ℕ → ℝ} (grow : Tendsto μ atTop atTop) :
    Tendsto (fun i => (upperBudget (μ i) (margin (μ i)):ℝ)/μ i) atTop (𝓝 1) := by
  have van := (margin_limits grow).2.2
  have inv : Tendsto (fun i => (μ i)⁻¹) atTop (𝓝 0) := grow.inv_tendsto_atTop
  have upper : Tendsto (fun i => 1+2*(margin (μ i)/μ i)+2*(μ i)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add (van.const_mul 2)).add (inv.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => (1:ℝ)) tendsto_const_nhds upper
  · filter_upwards [grow.eventually_gt_atTop 0] with i hi
    apply (le_div_iff₀ hi).2
    simp only [one_mul,upperBudget,Nat.cast_add]
    linarith [Nat.le_ceil (μ i+margin (μ i)),Nat.le_ceil (margin (μ i)),margin_pos (μ i)]
  · filter_upwards [grow.eventually_gt_atTop 0] with i hi
    have h := margin_pos (μ i)
    apply (div_le_iff₀ hi).2
    simp only [upperBudget,Nat.cast_add]
    have a := Nat.ceil_lt_add_one (add_nonneg hi.le h.le)
    have b := Nat.ceil_lt_add_one h.le
    have eq : (1+2*(margin (μ i)/μ i)+2*(μ i)⁻¹)*μ i=μ i+2*margin (μ i)+2 := by field_simp
    linarith [eq]

end Green51ShearLibraries

#print axioms Green51ShearLibraries.margin
#print axioms Green51ShearLibraries.margin_pos
#print axioms Green51ShearLibraries.margin_limits
#print axioms Green51ShearLibraries.asymptotic_budget
