import Green39OptimalCatalogueCrossover

/-! # The catalogue budget for fixed-confidence adaptive progression covering -/

open Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39RelativeDirectionFrequency Green39OptimalDirectionCatalogue
open Green39DirectionCatalogueWindow Green39CouponWindowScale

namespace Green39DirectionMenuTransition

theorem envelope {c t : ℝ} (n : Prime → ℕ)
    (size : Tendsto (fun p => (n p:ℝ)/scale c p) atTop (𝓝 t)) :
    Tendsto (fun p : Prime => n p*centre 1 c 1 p+16/(J p:ℝ)^6) atTop (𝓝 t) := by
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have h := (size.mul (centred c 1)).add ((inv.pow 6).const_mul 16)
  simp only [mul_one,zero_pow (by decide : 6≠0),mul_zero,add_zero] at h
  apply h.congr;intro p
  change ((n p:ℝ)/scale c p)*(scale c p*centre 1 c 1 p)+16*(1/(J p:ℝ))^6=_
  field_simp [(scale_pos c p).ne']

theorem low {c : ℝ} (n : Prime → ℕ)
    (size : Tendsto (fun p => (n p:ℝ)/scale c p) atTop (𝓝 0)) :
    Tendsto (best c n) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall (fun p => (Green39OptimalDirectionCatalogue.unit c n p).1))
    (Green39OptimalDirectionCatalogue.upper c n) (envelope n size)

theorem high {c : ℝ} (rare : 8*exp (-c)<1) (n : Prime → ℕ)
    (size : Tendsto (fun p => (n p:ℝ)/scale c p) atTop atTop) :
    Tendsto (best c n) atTop (𝓝 1) := by
  have lower := (tendsto_const_nhds (x:=(1:ℝ))).sub (supercritical rare n size)
  simp only [sub_zero] at lower
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    (fun p => extract c n p) (fun p => (Green39OptimalDirectionCatalogue.unit c n p).2)

noncomputable def budget (c t : ℝ) (p : Prime) : ℕ := ⌊t*scale c p⌋₊

theorem rounding (c : ℝ) {t : ℝ} (tp : 0 ≤ t) :
    Tendsto (fun p : Prime => (budget c t p:ℝ)/scale c p) atTop (𝓝 t) := by
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ)) (scale_top c)
  have low := (tendsto_const_nhds (x:=t)).sub inv
  simp only [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
  · intro p
    have pos := scale_pos c p
    apply (le_div_iff₀ pos).mpr
    rw [sub_mul,div_mul_cancel₀ _ pos.ne']
    unfold budget
    linarith only [Nat.lt_floor_add_one (t*scale c p)]
  · intro p
    exact (div_le_iff₀ (scale_pos c p)).mpr (Nat.floor_le (mul_nonneg tp (scale_pos c p).le))

theorem random_menu {c t : ℝ} (rare : 8*exp (-c)<1) (tp : 0 ≤ t) :
    Tendsto (fun p : Prime => 1-failure c (budget c t) p) atTop (𝓝 (1-exp (-t))) :=
  tendsto_const_nhds.sub (crossover rare _ (rounding c tp))

theorem optimal_menu {c t : ℝ} (rare : 8*exp (-c)<1) (tp : 0 ≤ t) :
    Tendsto (best c (budget c t)) atTop (𝓝 (1-exp (-t))) :=
  Green39OptimalCatalogueCrossover.sharp rare _ (rounding c tp)

noncomputable def powerBudget (a : ℝ) (p : Prime) : ℕ := ⌊(K p:ℝ)^a⌋₊

theorem below_exponent {a c : ℝ} (below : a<exp (-c)) :
    Tendsto (best c (powerBudget a)) atTop (𝓝 0) := by
  apply low
  have fall := tendsto_exp_neg_atTop_nhds_zero.comp ((log_top.comp sample_top).const_mul_atTop (sub_pos.mpr below))
  apply squeeze_zero' (Eventually.of_forall (fun p => div_nonneg (Nat.cast_nonneg _) (scale_pos c p).le)) _ fall
  filter_upwards [sample_top.eventually_ge_atTop (1:ℕ)] with p one
  have kp : 0<(K p:ℝ) := by exact_mod_cast (show 0<K p by omega)
  apply (div_le_div_of_nonneg_right (Nat.floor_le (rpow_pos_of_pos kp a).le) (scale_pos c p).le).trans_eq
  change (K p:ℝ)^a/exp (exp (-c)*log (K p))=exp (-((exp (-c)-a)*log (K p)))
  rw [rpow_def_of_pos kp,←exp_sub];congr 1;ring

theorem above_exponent {a c : ℝ} (rare : 8*exp (-c)<1) (above : exp (-c)<a) :
    Tendsto (best c (powerBudget a)) atTop (𝓝 1) := by
  apply high rare
  have growing := tendsto_exp_atTop.comp ((log_top.comp sample_top).const_mul_atTop (sub_pos.mpr above))
  have lower := growing.const_mul_atTop (by norm_num : (0:ℝ)<1/2)
  have ap : 0<a := (exp_pos _).trans above
  have numerator := tendsto_exp_atTop.comp ((log_top.comp sample_top).const_mul_atTop ap)
  apply Filter.tendsto_atTop_mono' _ _ lower
  filter_upwards [sample_top.eventually_ge_atTop (1:ℕ),numerator.eventually_ge_atTop (2:ℝ)] with p one two
  have kp : 0<(K p:ℝ) := by exact_mod_cast (show 0<K p by omega)
  have back : (K p:ℝ)^a=exp (a*log (K p)) := by rw [rpow_def_of_pos kp,mul_comm]
  have l := Nat.lt_floor_add_one ((K p:ℝ)^a)
  have h : (K p:ℝ)^a/2≤(powerBudget a p:ℝ) := by
    change 2≤exp (a*log (K p)) at two
    unfold powerBudget;rw [←back] at two;linarith only [l,two]
  apply le_trans _ (div_le_div_of_nonneg_right h (scale_pos c p).le)
  change 1/2*exp ((a-exp (-c))*log (K p)) ≤ (K p:ℝ)^a/2/exp (exp (-c)*log (K p))
  rw [back,sub_mul,exp_sub];exact le_of_eq (by ring)

#print axioms below_exponent
#print axioms above_exponent
#print axioms low
#print axioms high
#print axioms optimal_menu
#print axioms random_menu

end Green39DirectionMenuTransition
