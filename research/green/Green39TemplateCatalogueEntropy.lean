import Green39SuccessfulExtensions
import Green39TemplateCountBounds
import Green39TemplateBudgetScale

/-!
# The number of fixed templates succeeding near the prime critical window

The boundary code gives an exponential upper bound in k log k. A successful interval
with slack supplies an exponential lower bound on the same scale.
-/

open Finset Real Filter Topology Green39SuccessfulExtensions Green39SuccessfulTemplateCount
open Green39TemplateBudgetScale Green39CouponWindowScale
open scoped Classical Pointwise

namespace Green39TemplateCatalogueEntropy

theorem upper (c ρ : ℝ) (rp : 0<ρ) : ∃ B : ℝ, 0<B ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      log ((useful p k (budget c k) ρ).card:ℝ) ≤ B*k*log k := by
  obtain ⟨D,dp,bound⟩ := typical_bound c ρ rp
  refine ⟨7+6*(D:ℝ),by positivity,?_⟩
  filter_upwards [bound,eventually_ge_atTop (2*D),eventually_ge_atTop (4:ℕ),
    log_top.eventually_ge_atTop (-c)] with k h cut big lg
  intro p inst root
  have b := h p root (budget c k) (Nat.floor_le (mul_nonneg (Nat.cast_nonneg k)
    (show 0≤log k+c by linarith only [lg])))
  exact Green39TemplateCountBounds.upper big cut (root ▸ Nat.lt_succ_sqrt' p) b

theorem lower {ρ a c x : ℝ} (ro : ρ<1) (start : -log (1-ρ)<a) (gap : a<c)
    (slack : x<c-a) : ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      x*k*log k < log ((useful p k (budget c k) ρ).card:ℝ) := by
  let j := fun k => budget c k - budget a k
  let B := c-a+1
  have bp : 0<B := by dsimp [B]; linarith only [gap]
  have delta := difference gap.le
  have diff : Tendsto (fun k : ℕ => (j k:ℝ)/k) atTop (𝓝 (c-a)) := delta
  have logconst := tendsto_const_nhds.div_atTop (a:=log (2*B)) log_top
  have product := diff.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub logconst)
  simp only [sub_zero,mul_one] at product
  have bounded : c-a<B := by dsimp [B];linarith
  filter_upwards [plenty ro start gap,range_budget c,diff.eventually_lt_const bounded,
    diff.eventually (lt_mem_nhds (sub_pos.mpr gap)),product.eventually (lt_mem_nhds slack),
    log_top.eventually_gt_atTop (0:ℝ)] with k rich ⟨kp,_,half⟩ bound pos rate lg
  intro p inst root
  let m := budget c k
  let h := budget a k
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  have sq : k^2≤p := root ▸ Nat.sqrt_le' p
  have hm : h ≤ m := mono gap.le k
  have jp : 0<j k := by exact_mod_cast ((div_pos_iff_of_pos_right kr).mp pos)
  have co : (j k:ℝ)≤B*k := (div_le_iff₀ kr).mp bound.le
  have base := Green39TemplateCountBounds.lower hm sq half jp kp bp co
  have ample := rich p root
  change (p-h).choose (j k) ≤ (useful p k m ρ).card at ample
  have fit : j k≤p-h := by dsimp [j,h,m] at *;omega
  have pres : 0<((p-h).choose (j k):ℝ) := by exact_mod_cast Nat.choose_pos fit
  have ampleR : ((p-h).choose (j k):ℝ) ≤ ((useful p k m ρ).card:ℝ) := by exact_mod_cast ample
  have b := base.trans (log_le_log pres ampleR)
  refine lt_of_lt_of_le ?_ b
  change x < (j k:ℝ)/k*(1-log (2*B)/log k) at rate
  have rr := (lt_div_iff₀ (mul_pos kr lg)).mp
    (show x < (j k:ℝ)*(log k-log (2*B))/(k*log k) by
      convert rate using 1
      field_simp)
  change x * ↑k * log ↑k < ↑(j k) * (log ↑k - log (2 * B))
  linarith only [rr]

#print axioms upper
#print axioms lower

end Green39TemplateCatalogueEntropy
