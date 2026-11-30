import Green39SharpAffineHoles
import FormalConjectures.GreensOpenProblems.«39»

/-! # The prime parameter and unrestricted covering event in Green 39 -/

open Finset Filter Topology Real Green39CatalogueTails Green39ReflectedCentres
open Green39AdaptiveAffineHoles Green39SharpAffineHoles Green39IndependentSliceProbability
open Green39SampledCentreMaps Green39SliceExtensions Green39CyclicAffineCatalogue
open Green39SampledExchange
open scoped Classical Pointwise

namespace Green39PrimeAffineThreshold

abbrev Prime := {p : ℕ // p.Prime}

noncomputable def sharpProportion (p : Prime) (c : ℕ) (ε : ℝ) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (succeeds p.val c ε) p.val.sqrt

theorem prime_order_top : Tendsto (fun p : Prime => p.val) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨q,ge,pr⟩ := Nat.exists_infinite_primes b
  filter_upwards [eventually_ge_atTop (⟨q,pr⟩ : Prime)] with p hp using ge.trans hp

/-- With high probability the optimum uncovered fraction is within ε of exp(−c).
The lower inequality also holds after charging every extra centre its sample-size cost. -/
theorem sharp_threshold {c : ℕ} (cp : 0<c) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun p : Prime => sharpProportion p c ε) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have rate := (sqrt_top.comp prime_order_top).eventually (failure_vanishes cp he (sub_pos.mpr ha))
    filter_upwards [rate] with p small
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have fit : p.val.sqrt≤Fintype.card (ZMod p.val) := by simp [Nat.sqrt_le_self]
    have sum := complement_chance fit (succeeds p.val c ε)
    have bound : chance (fun A => ¬succeeds p.val c ε A) p.val.sqrt < 1-a := small p.val rfl
    unfold sharpProportion
    linarith only [bound,sum]
  · intro a ha
    filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have fit : p.val.sqrt≤Fintype.card (ZMod p.val) := by simp [Nat.sqrt_le_self]
    have sum := complement_chance fit (succeeds p.val c ε)
    have pos : 0 ≤ chance (fun A => ¬succeeds p.val c ε A) p.val.sqrt := by unfold chance;positivity
    unfold sharpProportion
    linarith

theorem source_proportion {p k c : ℕ} [NeZero p] (fit : k≤p) :
    (Green39.proportionCoverable p k c:ℝ) =
      chance (fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card≤c ∧ A+T=univ) k := by
  unfold Green39.proportionCoverable chance good
  rw [dif_neg (NeZero.ne p),if_neg (Nat.not_lt.mpr fit)]
  push_cast
  simp only [card_powersetCard,card_univ,ZMod.card]
  congr 2
  apply congrArg Finset.card
  ext A
  simp

theorem affine_cover_le_source {p k c : ℕ} [NeZero p] (fit : k≤p) :
    chance (fun A : Finset (ZMod p) => ∃ s : Shape p c,
      A+images (transforms s) A=univ) k ≤ (Green39.proportionCoverable p k (c*k):ℝ) := by
  rw [source_proportion fit]
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A h
  obtain ⟨size,s,all⟩ := mem_good.mp h
  refine mem_good.mpr ⟨size,images (transforms s) A,?_,all⟩
  simpa only [←size] using images_size (transforms s) A

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

noncomputable def affineProportion (p : Prime) (c : ℕ) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  chance (fun A : Finset (ZMod p.val) => ∃ s : Shape p.val c,
    A+images (transforms s) A=univ) p.val.sqrt

/-- The 100k budget when the centres must lie in 100 affine images of the sample. -/
theorem hundred_affine_fails : Tendsto (fun p : Prime => affineProportion p 100) atTop (𝓝 0) := by
  let ε := exp (-(100:ℝ))/2
  have he : 0<ε := by dsimp [ε];positivity
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with p
    exact ha.trans_le (show 0 ≤ affineProportion p 100 by unfold affineProportion chance;positivity)
  · intro a ha
    have rate := (sqrt_top.comp prime_order_top).eventually
      (uniform_moduli (c:=100) (by decide) he ha)
    filter_upwards [rate] with p small
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have bound : chance (bad p.val 100 ε) p.val.sqrt < a := small p.val rfl
    unfold affineProportion
    apply lt_of_le_of_lt _ bound
    apply Green39TypicalDifferenceSet.chance_mono
    rintro A ⟨s,cover⟩
    refine ⟨s,∅,?_⟩
    unfold repairCharge
    rw [Finset.union_empty,cover]
    simp only [compl_univ,card_empty,Nat.cast_zero,mul_zero,add_zero]
    have ep := (exp_pos (-(100:ℝ))).le
    exact mul_nonneg (by dsimp [ε];linarith) (by positivity)

#print axioms hundred_affine_fails

#print axioms sharp_threshold
#print axioms source_proportion
#print axioms affine_cover_le_source

end Green39PrimeAffineThreshold
