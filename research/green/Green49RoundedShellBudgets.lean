import Green49BallShellConcentration

/-! # Exponential growth of full outside-shell budgets -/

open Real Filter
open scoped Topology
namespace Green49RoundedShellBudgets

open Green49EntropyVolumeLimits Green49BinomialModeBounds Green49BallShellConcentration

noncomputable def rounded (q : ℝ) (k : ℕ) : ℕ := ⌊q*k⌋₊

theorem floor_ratio {q : ℝ} (qp : 0<q) (B : ℕ → ℕ) (grow : Tendsto B atTop atTop) :
    Tendsto (fun n => (rounded q (B n):ℝ)/B n) atTop (𝓝 q) := by
  have bg : Tendsto (fun n => (B n:ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr grow
  have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (bg.const_mul_atTop qp)
  apply ((show Tendsto (fun n => (⌊q*(B n)⌋₊:ℝ)/(q*(B n))*q) atTop (𝓝 q) by
    simpa only [one_mul, Function.comp_apply] using h.mul_const q)).congr'
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n bn
  unfold rounded
  field_simp

theorem dimension_growth (B : ℕ → ℕ) {β : ℝ} (bp : 0<β)
    (block : Tendsto (fun n => (B n:ℝ)/n) atTop (𝓝 β)) : Tendsto B atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply ((show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).atTop_mul_pos bp block).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  field_simp

/-- Re-express a rate per outside bit as a rate per ambient bit. -/
theorem change_scale (B : ℕ → ℕ) (a : ℕ → ℝ) {β t : ℝ} (bp : 0<β)
    (block : Tendsto (fun n => (B n:ℝ)/n) atTop (𝓝 β))
    (rate : Tendsto (fun n => a n/B n) atTop (𝓝 t)) :
    Tendsto (fun n => a n/n) atTop (𝓝 (β*t)) := by
  apply (block.mul rate).congr'
  filter_upwards [(dimension_growth B bp block).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with n bn nn
  field_simp

/-- The cost and coverage limits of complete shells on either side of the radius density. -/
theorem rounded_law (R D : ℕ → ℕ) {p q β : ℝ} (pp : 0<p) (ph : p<1/2)
    (qp : 0<q) (qh : q<1/2) (bp : 0<β) (fit : ∀ n, D n≤n)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p))
    (block : Tendsto (fun n => ((n-D n:ℕ):ℝ)/n) atTop (𝓝 β)) :
    let m := fun n => volume (n-D n) (rounded q (n-D n))
    Tendsto (fun n => log (m n)/n) atTop (𝓝 (β*binEntropy q)) ∧
    (q<p → Tendsto (fun n => fraction n (D n) (R n) (m n)) atTop (𝓝 0)) ∧
    (p<q → Tendsto (fun n => fraction n (D n) (R n) (m n)) atTop (𝓝 1)) := by
  let B := fun n => n-D n
  let S := fun n => rounded q (B n)
  have grow := dimension_growth B bp block
  have ratio := floor_ratio qp B grow
  have cut := change_scale B (fun n => (S n:ℝ)) bp block ratio
  have cost := volume_rate B S qp qh grow ratio
  exact ⟨change_scale B _ bp block cost, shell_law R D S pp ph qp (by linarith) bp fit radius block cut⟩

end Green49RoundedShellBudgets

#print axioms Green49RoundedShellBudgets.rounded_law
