import Green51ExactTilingTransition

/-! # Explicit menu budgets attaining the threshold for exact covers -/

open scoped Pointwise

open Finset Filter Topology Real Function
namespace Green51ExactTilingMenus
open scoped Classical Pointwise

noncomputable def abundant_budget (b : ℕ) := calibrated_menu b b

theorem abundant_rate : Tendsto (fun b => (abundant_budget b:ℝ)*hit_rate b) atTop atTop := by
  apply tendsto_atTop_mono' (f₁:=fun b : ℕ => (b:ℝ)) atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
  have pos := hit_positive bp
  have h := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one ((b:ℝ)/hit_rate b))
  unfold abundant_budget calibrated_menu
  push_cast
  linarith

theorem abundant_entropy : Tendsto (fun b => log ((abundant_budget b:ℝ)+1)/(b:ℝ)) atTop (𝓝 1) := by
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ln : Tendsto (fun b : ℕ => log (b:ℝ)/b) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp grow
  have cap := ((tendsto_const_nhds (x:=log 5)).div_atTop grow).add ln
  rw [zero_add] at cap
  have resid : Tendsto (fun b => log (((abundant_budget b:ℝ)+1)*hit_rate b)/b) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
    all_goals
      filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
      have pos := hit_positive bp
      have maxp := hit_le_one bp
      have lo := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one ((b:ℝ)/hit_rate b))
      have hi := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (by positivity : (0:ℝ)≤b) pos.le))
      have one : (1:ℝ)≤b := by exact_mod_cast bp
      unfold abundant_budget calibrated_menu
      push_cast
    · exact div_nonneg (log_nonneg (by linarith)) (by positivity)
    · have h := log_le_log (by positivity : 0<(((⌊(b:ℝ)/hit_rate b⌋₊:ℕ):ℝ)+3+1)*hit_rate b)
          (show (((⌊(b:ℝ)/hit_rate b⌋₊:ℕ):ℝ)+3+1)*hit_rate b≤5*b by linarith)
      rw [log_mul (x:=5) (y:=(b:ℝ)) (by norm_num) (by positivity)] at h
      simpa only [add_div] using div_le_div_of_nonneg_right h (show (0:ℝ)≤b by positivity)
  have full := resid.sub logarithmic_rate
  norm_num at full
  apply full.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
  change log (_*hit_rate b)/_ - _=_
  rw [log_mul (by positivity) (hit_positive bp).ne',add_div]
  ring

theorem distinct_coordinates (X : Type*) [AddGroup X] [DecidableEq X] [Fintype X] [Nontrivial X] (L : ℕ) :
    (coordinate_menu X L).card=L := by
  have inj : Injective (coordinate_kernel X (L:=L)) := by
    intro i j eq
    by_contra ij
    obtain ⟨a,ha⟩ := exists_ne (0:X)
    let x : Fin L → X := fun k => if k=j then a else 0
    have mem : x∈coordinate_kernel X i := mem_filter.mpr ⟨mem_univ _,by simp [x,ij]⟩
    rw [eq] at mem
    exact ha (by simpa [x] using (mem_filter.mp mem).2)
  simp [coordinate_menu,card_image_of_injective _ inj]

theorem realized_threshold :
    Tendsto (fun n : ℕ => success_fraction (coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))) (n+2)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => log (((coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))).card:ℝ)+1)/(n+2)) atTop (𝓝 1) := by
  have grow : Tendsto (fun n : ℕ => n+2) atTop atTop := tendsto_add_atTop_nat 2
  refine ⟨above_window _ _ (fun n => ZMod.card _) grow
    (Eventually.of_forall (fun n => by unfold abundant_budget calibrated_menu;omega)) (abundant_rate.comp grow),?_⟩
  have count (n : ℕ) : (coordinate_menu (ZMod (n+2)) (abundant_budget (n+2))).card=abundant_budget (n+2) := by
    haveI : Fact (1 < n+2) := ⟨by omega⟩
    exact distinct_coordinates _ _
  simpa only [count,Nat.cast_add,Nat.cast_ofNat,Function.comp_def] using abundant_entropy.comp grow

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.abundant_budget
#print axioms Green51ExactTilingMenus.abundant_rate
#print axioms Green51ExactTilingMenus.abundant_entropy
#print axioms Green51ExactTilingMenus.distinct_coordinates
#print axioms Green51ExactTilingMenus.realized_threshold
