import Erdos478LogarithmicBandWidth

/-! # Mertens differences for selected primes in moving power bands -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real BandWeights
noncomputable section

/-- The reciprocal mass on (a,b] has a limit from the selected prime number
theorem alone when log(a)/log(b) tends to a number strictly between zero and one. -/
theorem power_band_mass {P : ℕ → Prop} {c : ℝ} (hc : 0<c) (input : countingInput P c)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop, a n≤b n) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun n => log (a n)/log (b n)) atTop (𝓝 β)) :
    Tendsto (fun n => harmonicMass P (b n)-harmonicMass P (a n)) atTop (𝓝 (c*(-log β))) := by
  have W := log_width ha hb hp ratio
  have W' : Tendsto (fun n => log (log ((b n:ℝ)+1))-log (log ((a n:ℝ)+1))) atTop (𝓝 (-log β)) := by
    have h := (W.add (loglog_succ.comp hb)).sub (loglog_succ.comp ha)
    rw [add_zero,sub_zero] at h
    apply h.congr
    intro n
    change (log (log (b n))-log (log (a n))+(log (log ((b n:ℝ)+1))-log (log (b n))))-
      (log (log ((a n:ℝ)+1))-log (log (a n)))=_
    ring
  have denom : Tendsto (fun n => log ((a n:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop.comp ha).atTop_add tendsto_const_nhds)
  have pos : 0< -log β := neg_pos.mpr (log_neg hp h1)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    have div := (div_lt_iff₀ pos).mpr hz
    obtain ⟨d,lo,hi⟩ := exists_between (max_lt div hc)
    have hd := (le_max_right (z/(-log β)) 0).trans lo.le
    have low := (W'.const_mul d).sub (denom.const_div_atTop (c+1-d))
    rw [sub_zero] at low
    have bound := ha.eventually (moving_band_sandwich input hd hi (show c<c+1 by linarith))
    have dz := (div_lt_iff₀ pos).mp ((le_max_left _ _).trans_lt lo)
    filter_upwards [order,bound,low.eventually_const_lt dz] with n hn h zlow
    exact zlow.trans_le (h (b n) hn).1
  · intro z hz
    have div := (lt_div_iff₀ pos).mpr hz
    obtain ⟨e,lo,hi⟩ := exists_between div
    have up := (W.const_mul e).add (denom.const_div_atTop (e-0))
    rw [add_zero] at up
    have bound := ha.eventually (moving_band_sandwich input (le_refl 0) hc lo)
    filter_upwards [order,bound,up.eventually_lt_const ((lt_div_iff₀ pos).mp hi)] with n hn h small
    exact (h (b n) hn).2.trans_lt small

#print axioms power_band_mass
end
end Erdos478.CollisionPatterns
