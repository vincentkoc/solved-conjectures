import Green39FewImages

/-! # Lower tail for affine covering budgets measured in logarithms of the modulus -/

open Real Filter Topology Finset Green39CountingAffineCovers Green39FewImages
open Green39IndependentSliceProbability
open scoped Classical

namespace Green39SmallBudgetTail

theorem lower_rate {d : ℝ} (dp : 0<d) (quarter : d<1/4) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      chance (complete p ⌊d*log p⌋₊) k ≤ 1/(k:ℝ) := by
  let a := d+1/4
  have half : a<1/2 := by dsimp [a];linarith
  have gap : 0<a-2*d := by dsimp [a];linarith
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [few_images half,top.eventually_ge_atTop (d*log 4/(a-2*d)),
    top.eventually_ge_atTop (1/d),eventually_ge_atTop (1:ℕ)] with k bound more enough kp
  intro p _ eq
  have pp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have fit : k≤p := eq ▸ Nat.sqrt_le_self p
  have logge := log_le_log kk (show (k:ℝ)≤p by exact_mod_cast fit)
  have pos : 1≤d*log (p:ℝ) := by
    have large := (div_le_iff₀ dp).mp (enough.trans logge)
    linarith only [large]
  have room := (div_le_iff₀ gap).mp more
  have cap := mul_le_mul_of_nonneg_left (sqrt_log_cap eq kp) dp.le
  apply bound p eq _ (Nat.floor_pos.mpr pos)
  apply (Nat.floor_le (by linarith only [pos] : 0≤d*log (p:ℝ))).trans
  linarith only [cap,room]

#print axioms lower_rate

end Green39SmallBudgetTail
