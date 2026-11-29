import Erdos478ForecastPrimeBands

/-! # Relative logarithmic width of moving prime-length bands -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real BandWeights
noncomputable section

theorem loglog_succ : Tendsto (fun n : ℕ => log (log (n+1))-log (log n)) atTop (𝓝 0) := by
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (tendsto_log_nat_add_one_sub_log.div_atTop l).add_const 1
  rw [zero_add] at h
  have r : Tendsto (fun n : ℕ => log (n+1)/log n) atTop (𝓝 1) := by
    apply h.congr'
    filter_upwards [l.eventually_gt_atTop 0] with n hn
    change (log (n+1)-log n)/log n+1=_
    change 0<log n at hn
    field_simp [hn.ne']
    ring
  have fin := (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp r
  rw [log_one] at fin
  apply fin.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have np : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  exact log_div (log_pos (by linarith : 1<(n:ℝ)+1)).ne' (log_pos np).ne'

theorem log_width {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    {β : ℝ} (hp : 0<β) (ratio : Tendsto (fun n => log (a n)/log (b n)) atTop (𝓝 β)) :
    Tendsto (fun n => log (log (b n))-log (log (a n))) atTop (𝓝 (-log β)) := by
  have h := ((continuousAt_log hp.ne').tendsto.comp ratio).neg
  apply h.congr'
  filter_upwards [ha.eventually_ge_atTop 2,hb.eventually_ge_atTop 2] with n hn hm
  have ap := log_pos (by exact_mod_cast (show 1<a n by omega) : 1<(a n:ℝ))
  have bp := log_pos (by exact_mod_cast (show 1<b n by omega) : 1<(b n:ℝ))
  change -log (log (a n)/log (b n))=_
  rw [log_div ap.ne' bp.ne']
  ring

/-- Reindex the local bounds by the actual integer endpoints H and J. -/
theorem moving_band_sandwich {P : ℕ → Prop} {c d e : ℝ} (input : countingInput P c)
    (hd : 0≤d) (dc : d<c) (ce : c<e) :
    ∀ᶠ H : ℕ in atTop, ∀ J, H≤J →
      d*(log (log ((J:ℝ)+1))-log (log ((H:ℝ)+1)))-(e-d)/log ((H:ℝ)+1)≤
        harmonicMass P J-harmonicMass P H ∧
      harmonicMass P J-harmonicMass P H≤
        e*(log (log J)-log (log H))+(e-d)/log ((H:ℝ)+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (prime_reciprocal_bands input hd dc ce)
  filter_upwards [eventually_ge_atTop (N+3)] with H hH
  intro J hJ
  let k := H-3
  let m := J-H
  have h := hN k (by dsimp [k]; omega) m
  have hk : k+3=H := by dsimp [k]; omega
  have hm : k+m+3=J := by dsimp [k,m]; omega
  rw [hk,hm] at h
  have a : (4:ℝ)+k=(H:ℝ)+1 := by exact_mod_cast (show 4+k=H+1 by omega)
  have b : (4:ℝ)+k+m=(J:ℝ)+1 := by exact_mod_cast (show 4+k+m=J+1 by omega)
  have u : (3:ℝ)+k=H := by exact_mod_cast (show 3+k=H by omega)
  have v : (3:ℝ)+k+m=J := by exact_mod_cast (show 3+k+m=J by omega)
  rw [b,v,a,u] at h
  exact h

#print axioms loglog_succ
#print axioms log_width
#print axioms moving_band_sandwich
end
end Erdos478.CollisionPatterns
