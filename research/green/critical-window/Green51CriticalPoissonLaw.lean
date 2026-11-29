import Green51PoissonPartialLimits

/-! # Poisson point probabilities for all missing nonzero sums at the critical scale -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem critical_point_mass (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t))
    (b : ℕ) : Tendsto (fun n => pointMass (Half n) b (p n))
    atTop (𝓝 ((Real.exp (-t))^b/b.factorial*Real.exp (-Real.exp (-t)))) := by
  let rate := Real.exp (-t)
  have pzero := (critical_parameters _ p (tendsto_natCast_atTop_atTop.comp volume_grows) positive center).2.2
  have bounds := positive.and (pzero.eventually_lt_const (by norm_num : (0:ℝ)<1))
  have ge : Tendsto (fun s : ℕ => 2*s) atTop atTop := tendsto_atTop_mono (f:=id) (fun s => by dsimp; omega) tendsto_id
  have go : Tendsto (fun s : ℕ => 2*s+1) atTop atTop := tendsto_atTop_mono (f:=fun s : ℕ => 2*s) (fun s => by omega) ge
  have ser := poisson_series_limit rate b
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨s,hs⟩ := ((ser.comp go).eventually_const_lt hx).exists
    have lower := (partial_critical_limit p positive center b (2*s+1)).eventually_const_lt hs
    filter_upwards [bounds,lower] with n hn h
    exact h.trans_le (probability_bracket (V:=Half n) b s hn.1 hn.2.le).1
  · intro x hx
    obtain ⟨s,hs⟩ := ((ser.comp ge).eventually_lt_const hx).exists
    have upper := (partial_critical_limit p positive center b (2*s)).eventually_lt_const hs
    filter_upwards [bounds,upper] with n hn h
    exact ((probability_bracket (V:=Half n) b s hn.1 hn.2.le).2).trans_lt h

end Green51PoissonRows

#print axioms Green51PoissonRows.critical_point_mass
