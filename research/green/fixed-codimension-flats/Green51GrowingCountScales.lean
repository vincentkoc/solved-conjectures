import Green51CriticalVacancyScale

/-! # Normalizing vacancy counts around a growing target -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real
open scoped Topology

theorem center_grows {V L : ℕ → ℝ} (pos : ∀ n,0< V n) (g : Tendsto V atTop atTop)
    {x : ℝ} (h : Tendsto (fun n => (L n-V n)/sqrt (V n)) atTop (𝓝 x)) :
    Tendsto (fun n => L n/V n) atTop (𝓝 1) ∧ Tendsto L atTop atTop := by
  have s := (h.div_atTop (tendsto_sqrt_atTop.comp g)).add_const (1:ℝ)
  rw [zero_add] at s
  have ratio : Tendsto (fun n => L n/V n) atTop (𝓝 1) := by
    apply s.congr'
    apply Eventually.of_forall
    intro n
    change (L n-V n)/sqrt (V n)/sqrt (V n)+1=_
    rw [div_div,←sq,sq_sqrt (pos n).le]
    field_simp [(pos n).ne']
    ring
  refine ⟨ratio,(ratio.pos_mul_atTop zero_lt_one g).congr' (Eventually.of_forall fun n => ?_)⟩
  exact div_mul_cancel₀ _ (pos n).ne'

theorem count_shift {V L c : ℕ → ℝ} (pos : ∀ n,0< V n) (g : Tendsto V atTop atTop)
    {x : ℝ} (h : Tendsto (fun n => (L n-V n)/sqrt (V n)) atTop (𝓝 x))
    (cut : Tendsto (fun n => (c n-V n)/sqrt (V n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((sqrt (L n))^2-c n)/sqrt (L n)) atTop (𝓝 x) := by
  obtain ⟨rel,grow⟩ := center_grows pos g h
  have ratio := Real.continuous_sqrt.continuousAt.tendsto.comp rel
  rw [sqrt_one] at ratio
  have both := (h.sub cut).div ratio (by norm_num : (1:ℝ)≠0)
  rw [sub_zero,div_one] at both
  apply both.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n lp
  have vs := (sqrt_pos.mpr (pos n)).ne'
  have ls := (sqrt_pos.mpr lp).ne'
  change ((L n-V n)/sqrt (V n)-(c n-V n)/sqrt (V n))/sqrt (L n/V n)=_
  rw [sq_sqrt lp.le,sqrt_div lp.le]
  field_simp
  ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.center_grows
#print axioms Green51FixedCodimensionFlats.count_shift
