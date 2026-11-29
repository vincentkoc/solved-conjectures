import Erdos478ForecastBandProducts
import Erdos478UniformListFrequency

/-! # Adaptive list information for factorial-collision patterns on a moving band -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights GapSieve GapDensity SplittingDensity FirstCollision
open scoped Classical
noncomputable section

theorem prime_fraction_mono (X : ℕ) {E F : ℕ → Prop} (h : ∀ p, p.Prime → E p → F p) :
    fraction X E≤fraction X F := by
  unfold fraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have sub : (Nat.primesLE X).filter E⊆(Nat.primesLE X).filter F := by
    intro p hp
    obtain ⟨mem,hit⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,h p (Nat.mem_primesLE.mp mem).2 hit⟩
  exact_mod_cast card_le_card sub

theorem band_covered (P : Fin L → Forecast) (J H p : ℕ) :
    covered P (eligible J) p → covered P (forecastBand H J) p := by
  rintro ⟨i,h⟩
  exact ⟨i,Nat.eq_zero_of_le_zero ((errors_mono sdiff_subset (P i) _).trans h.le)⟩

/-- A list can be chosen after the prime-sampling cutoff. Its success mass is
bounded by the cube root of the relative logarithmic width of any fitting band. -/
theorem moving_band_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {a b L : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop, a n≤b n) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun n => log (a n)/log (b n)) atTop (𝓝 β))
    (fee : Tendsto (fun n => (L n:ℝ)/(a n:ℝ)) atTop (𝓝 0)) {R : ℝ} (hR : β^(1/3:ℝ)<R) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Fin (L n) → Forecast,
      fraction X (covered P (forecastBand (a n) (b n)))<R := by
  let ε := (R-β^(1/3:ℝ))/2
  have ep : 0<ε := half_pos (sub_pos.mpr hR)
  have bound := ((forecast_product_limit input ha hb order hp h1 ratio).add fee).add_const ε
  rw [add_zero] at bound
  have margin : β^(1/3:ℝ)+ε<R := by dsimp [ε]; linarith
  filter_upwards [ha.eventually_gt_atTop 0,bound.eventually_lt_const margin] with n hn h
  filter_upwards [list_frequency pit (J:=b n) hn ep] with X all
  intro P
  have here := all (L n) P (forecastBand (a n) (b n)) (fun l hl => by
    obtain ⟨p,q,s,u,v⟩ := forecastBand_mem.mp hl
    exact ⟨p,q,s,u.le,v⟩)
  have loss : ((L n-1:ℕ):ℝ)/(a n:ℝ)≤(L n:ℝ)/(a n:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (L n) 1) (Nat.cast_nonneg _)
  change fraction X _<forecastProduct (a n) (b n)+_+ε at here
  change forecastProduct (a n) (b n)+(L n:ℝ)/(a n:ℝ)+ε<R at h
  linarith only [here,loss,h]

/-- A list can be chosen after the prime-sampling cutoff. Its success mass is
bounded by the cube root of the relative logarithmic width of any fitting band. -/
theorem moving_list_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {a b L : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (order : ∀ᶠ n in atTop, a n≤b n) {β : ℝ} (hp : 0<β) (h1 : β<1)
    (ratio : Tendsto (fun n => log (a n)/log (b n)) atTop (𝓝 β))
    (fee : Tendsto (fun n => (L n:ℝ)/(a n:ℝ)) atTop (𝓝 0)) {R : ℝ} (hR : β^(1/3:ℝ)<R) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Fin (L n) → Forecast,
      fraction X (covered P (eligible (b n)))<R := by
  filter_upwards [moving_band_bound pit input ha hb order hp h1 ratio fee hR] with n hn
  filter_upwards [hn] with X hX
  intro P
  exact (prime_fraction_mono X (fun p _ => band_covered P (b n) (a n) p)).trans_lt (hX P)

#print axioms moving_band_bound
#print axioms band_covered
#print axioms moving_list_bound
end
end Erdos478.CollisionPatterns
