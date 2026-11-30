import Green39SampledDirectionCatalogue
import Green39RelativeDirectionFrequency
import Green39CatalogueTrialLimit

/-! # The critical window for a random catalogue of progression directions -/

open Filter Topology Real Finset Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39RelativeDirectionFrequency Green39SampledDirectionCatalogue

namespace Green39DirectionCatalogueWindow

noncomputable def failure (c : ℝ) (n : Prime → ℕ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  averageMiss p.val (K p) (width 1 c p) (n p)

theorem tails (c : ℝ) (n : Prime → ℕ) {b : ℝ} (pos : 0<b) :
    ∀ᶠ p : Prime in atTop,
      let x := b/scale c p
      let q := selected 1 c (fun r => b/scale c r) p
      (1-x)^(n p)-q ≤ failure c n p ∧ failure c n p ≤ (1-x)^(n p)+(1-q) := by
  filter_upwards [(scale_top c).eventually_ge_atTop b] with p large
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact bounds (Nat.sqrt_le_self p.val) (div_nonneg pos.le (scale_pos c p).le)
    ((div_le_one (scale_pos c p)).mpr large)

theorem crossover {c t : ℝ} (rare : 8*exp (-c)<1) (n : Prime → ℕ)
    (budget : Tendsto (fun p => (n p:ℝ)/scale c p) atTop (𝓝 t)) :
    Tendsto (failure c n) atTop (𝓝 (exp (-t))) := by
  let f := fun b : ℝ => exp (-b*t)
  have smooth : ContinuousAt f 1 := by dsimp [f];fun_prop
  have center : f 1=exp (-t) := by dsimp [f];ring_nf
  apply tendsto_order.2
  constructor
  · intro y lt
    have near : ∀ᶠ b in 𝓝[>] (1:ℝ), y<f b :=
      (smooth.tendsto.eventually_const_lt (center ▸ lt)).filter_mono nhdsWithin_le_nhds
    have side : ∀ᶠ b in 𝓝[>] (1:ℝ), 1<b := self_mem_nhdsWithin
    obtain ⟨b,hb,ok⟩ := (side.and near).exists
    have one : 1<b := hb
    have h := (Green39CatalogueTrialLimit.finite (scale_top c) budget b).sub (upper rare one)
    simp only [sub_zero] at h
    filter_upwards [h.eventually_const_lt ok,tails c n (by linarith only [one] : 0<b)] with p low bound
    exact low.trans_le bound.1
  · intro y lt
    have near : ∀ᶠ b in 𝓝[<] (1:ℝ), f b<y :=
      (smooth.tendsto.eventually_lt_const (center ▸ lt)).filter_mono nhdsWithin_le_nhds
    have above : ∀ᶠ b in 𝓝[<] (1:ℝ), 0<b :=
      (eventually_gt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have side : ∀ᶠ b in 𝓝[<] (1:ℝ), b<1 := self_mem_nhdsWithin
    obtain ⟨b,hb,pos,ok⟩ := (side.and (above.and near)).exists
    have one : b<1 := hb
    have h := (Green39CatalogueTrialLimit.finite (scale_top c) budget b).add
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (lower rare one))
    simp only [sub_self,add_zero] at h
    filter_upwards [h.eventually_lt_const ok,tails c n pos] with p hi bound
    exact bound.2.trans_lt hi

theorem supercritical {c : ℝ} (rare : 8*exp (-c)<1) (n : Prime → ℕ)
    (budget : Tendsto (fun p => (n p:ℝ)/scale c p) atTop atTop) :
    Tendsto (failure c n) atTop (𝓝 0) := by
  have hi := (Green39CatalogueTrialLimit.unbounded (scale_top c) budget (by norm_num : (0:ℝ)<1/2)).add
    ((tendsto_const_nhds (x:=(1:ℝ))).sub (lower rare (by norm_num : (1:ℝ)/2<1)))
  simp only [sub_self,add_zero] at hi
  apply squeeze_zero' _ _ hi
  · filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    unfold failure averageMiss Green39BurntgogiSlice.mean Green39IndependentSliceProbability.chance;positivity
  · exact ((tails c n (by norm_num : (0:ℝ)<1/2)).mono (fun _ h => h.2))

#print axioms crossover
#print axioms supercritical

end Green39DirectionCatalogueWindow
