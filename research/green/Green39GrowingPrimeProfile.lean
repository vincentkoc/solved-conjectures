import Green39SimultaneousOrderProfile

/-! # The whole prime-order profile, including saturation, on the canonical prime filter -/

open Real Filter Topology Finset Green39ListExpansionMinimum Green39SimultaneousOrderProfile
open Green39IndependentSliceProbability Green39PrimeAffineThreshold Green39AdaptiveAffineHoles
open scoped Classical Pointwise

namespace Green39GrowingPrimeProfile

private theorem clip (p x y : ℝ) (positive : 0≤y) : min p (x+y) ≤ min p x+y := by
  by_cases px : p≤x
  · rw [min_eq_left px]
    exact (min_le_left ..).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge px)]
    exact min_le_right ..

def far {p : ℕ} [NeZero p] (ε : ℝ) (k r : ℕ) (A : Finset (ZMod p)) : Prop :=
  ε*(k*log k) ≤ |(minimum k r A:ℝ)-min (p:ℝ) (k*log k+(r:ℝ)*(k-1:ℕ))|

theorem close {p k r h : ℕ} [NeZero p] {A : Finset (ZMod p)} {e ε : ℝ} (ep : 0≤e)
    (small : e<ε) (amp : 0<(k:ℝ)*log k) (hr : h≤r) (good : primeWithin e h k A) :
    ¬far ε k r A := by
  let x : ℝ := k*log k+(r:ℝ)*(k-1:ℕ)
  let y := e*((k:ℝ)*log k)
  have yp : 0≤y := mul_nonneg ep amp.le
  obtain ⟨lo,hi⟩ := good r hr
  have l : min (p:ℝ) x ≤ (minimum k r A:ℝ)+y := by
    have shift := clip p (x-y) y yp
    rw [sub_add_cancel] at shift
    have eq : x-y=(1-e)*k*log k+(r:ℝ)*(k-1:ℕ) := by dsimp [x,y];ring
    rw [eq] at shift
    exact shift.trans (add_le_add_left lo y)
  have u : (minimum k r A:ℝ) ≤ min (p:ℝ) x+y := by
    have eq : (1+e)*k*log k+(r:ℝ)*(k-1:ℕ)=x+y := by dsimp [x,y];ring
    rw [eq] at hi
    exact hi.trans (clip p x y yp)
  have slack : y<ε*(k*log k) := mul_lt_mul_of_pos_right small amp
  apply not_le.mpr
  change |(minimum k r A:ℝ)-min (p:ℝ) x|<ε*(k*log k)
  exact abs_lt.mpr ⟨by linarith only [l,slack],by linarith only [u,slack]⟩

noncomputable def deviation (r₀ : ℕ→ℕ) (ε : ℝ) (p : Prime) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (fun A : Finset (ZMod p.val) => ∃ r≥r₀ p.val.sqrt,far ε p.val.sqrt r A) p.val.sqrt

theorem uniform_limit (r₀ : ℕ→ℕ) (grows : Tendsto r₀ atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (deviation r₀ ε) atTop (𝓝 0) := by
  let e := min (ε/2) (1/2:ℝ)
  have epos : 0<e := lt_min (by positivity) (by norm_num)
  have esmall : e<1 := (min_le_right ..).trans_lt (by norm_num)
  have gap : e<ε := (min_le_left ..).trans_lt (by linarith)
  have top := sqrt_top.comp prime_order_top
  apply Metric.tendsto_nhds.mpr
  intro η positive
  obtain ⟨h,_,law⟩ := uniform_prime_profiles epos esmall positive
  filter_upwards [top.eventually law,(grows.comp top).eventually_ge_atTop h,top.eventually_ge_atTop (2:ℕ)] with p event hr big
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let k := p.val.sqrt
  change 2≤k at big
  have amp : 0<(k:ℝ)*log k := mul_pos (by exact_mod_cast (show 0<k by dsimp [k];omega))
    (log_pos (by exact_mod_cast big : (1:ℝ)<k))
  have bound := event p.val p.property rfl
  have mono : deviation r₀ ε p ≤ chance (fun A : Finset (ZMod p.val) => ¬primeWithin e h k A) k := by
    apply Green39TypicalDifferenceSet.chance_mono
    rintro A ⟨r,rr,far'⟩ good
    exact close epos.le gap amp (hr.trans rr) good far'
  have nonneg : 0≤deviation r₀ ε p := by unfold deviation chance;positivity
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg nonneg] using mono.trans_lt bound

#print axioms close
#print axioms uniform_limit

end Green39GrowingPrimeProfile
