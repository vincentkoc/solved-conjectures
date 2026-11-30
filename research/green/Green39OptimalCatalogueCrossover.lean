import Green39DirectionCatalogueProduct
import Green39OptimalDirectionCatalogue
import Green39DirectionCatalogueWindow

/-! # Sharp optimality of the random-catalogue crossover -/

open Filter Topology Real Finset Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39RelativeDirectionFrequency Green39OptimalDirectionCatalogue
open Green39DirectionCatalogueWindow

namespace Green39OptimalCatalogueCrossover

theorem product_cap (c : ℝ) (n : Prime → ℕ) : ∀ᶠ p : Prime in atTop,
    best c n p ≤ 1-(1-centre 1 c 1 p)^(n p)+16/(J p:ℝ)^6 := by
  have small : Tendsto (centre 1 c 1) atTop (𝓝 0) := by
    have h := (centred c 1).div_atTop (scale_top c)
    apply h.congr
    intro p;change scale c p*centre 1 c 1 p/scale c p=_
    field_simp [(scale_pos c p).ne']
  filter_upwards [Green39DirectionCatalogueProduct.uniform c,
    small.eventually_le_const (by norm_num : (0:ℝ)<1)] with p bound g1
  obtain ⟨D,nz,dim,eq⟩ := attained c n p
  have gp : 0≤centre 1 c 1 p := (exp_pos _).le
  have pw := pow_le_pow_of_le_one (sub_nonneg.mpr g1) (sub_le_self 1 gp) dim
  rw [eq]
  exact (bound D nz).trans (add_le_add (sub_le_sub_left pw 1) le_rfl)

theorem sharp {c t : ℝ} (rare : 8*exp (-c)<1) (n : Prime → ℕ)
    (budget : Tendsto (fun p => (n p:ℝ)/scale c p) atTop (𝓝 t)) :
    Tendsto (best c n) atTop (𝓝 (1-exp (-t))) := by
  have ctr := centred c 1
  have sm : Tendsto (centre 1 c 1) atTop (𝓝 0) := by
    apply (ctr.div_atTop (scale_top c)).congr
    intro p;change scale c p*centre 1 c 1 p/scale c p=_
    field_simp [(scale_pos c p).ne']
  have amp : Tendsto (fun p : Prime => n p*centre 1 c 1 p) atTop (𝓝 t) := by
    have h := budget.mul ctr
    simp only [mul_one] at h
    apply h.congr;intro p
    field_simp [(scale_pos c p).ne']
  have limit := Green39CatalogueTrialLimit.poisson sm amp
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have loss := (inv.pow 6).const_mul 16
  simp only [zero_pow (by decide : 6≠0),mul_zero] at loss
  have hi := ((tendsto_const_nhds (x:=(1:ℝ))).sub limit).add loss
  simp only [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_const_nhds (x:=(1:ℝ))).sub (crossover rare n budget)) hi
  · exact Eventually.of_forall fun p => extract c n p
  · filter_upwards [product_cap c n] with p h
    apply h.trans_eq
    change 1-(1-centre 1 c 1 p)^(n p)+16/(J p:ℝ)^6=1-(1-centre 1 c 1 p)^(n p)+16*(1/(J p:ℝ))^6
    simp [div_eq_mul_inv]

#print axioms product_cap
#print axioms sharp

end Green39OptimalCatalogueCrossover
