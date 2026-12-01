import Erdos478IntrinsicSampleSizes
import Erdos478FixedCollisionScaleLaws
import Erdos478FactorialBirthdaySamples

open Finset Filter
open scoped Topology Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds

def largestExcess (p : ℕ) : ℕ :=
  max 1 (((Ico 1 p).image (fun j : ℕ => j.factorial%p)).sup (excess (Ico 1 p) (fun j => j.factorial%p)))

noncomputable def tail (p : ℕ) (t : ℝ) : ℝ := factorialSurvival p (intrinsicSize p t)

theorem factorial_envelopes (p : ℕ → ℕ) {t l u : ℝ} (pt : 0 < t)
    (prime : ∀ᶠ n in atTop, (p n).Prime) (grow : Tendsto p atTop atTop)
    (many : Tendsto (fun n => factorialMass (p n)) atTop atTop)
    (lo : l < Real.exp (-(t^2)/2)) (hi : (1+t)*Real.exp (-t) < u) :
    ∀ᶠ n in atTop, l < tail (p n) t ∧ tail (p n) t < u := by
  obtain ⟨hg,hs,hf,rate⟩ := intrinsic_parameters p pt prime grow many
  apply fixed_envelopes (fun n => Ico 1 (p n)) (fun n j => j.factorial%(p n))
      (fun n => intrinsicSize (p n) t) hg
  · simpa only [Nat.card_Ico] using hf
  · exact many.eventually_gt_atTop 0
  · simpa only [Nat.card_Ico] using hs
  · simpa only [Nat.card_Ico,factorialMass,sampleMass] using rate
  · exact lo
  · exact hi

theorem uniform_mass_threshold {t l u : ℝ} (pt : 0 < t)
    (lo : l < Real.exp (-(t^2)/2)) (hi : (1+t)*Real.exp (-t) < u) :
    ∃ R : ℕ, ∀ p ≥ R, p.Prime → R ≤ factorialMass p → l < tail p t ∧ tail p t < u := by
  by_contra! fail
  choose p large prime many bad using fail
  have grow : Tendsto p atTop atTop := tendsto_atTop_mono large tendsto_id
  have mass : Tendsto (fun n => factorialMass (p n)) atTop atTop := tendsto_atTop_mono many tendsto_id
  obtain ⟨n,low,high⟩ := (factorial_envelopes p pt (Eventually.of_forall prime) grow mass lo hi).exists
  exact (not_le_of_gt high) (bad n low)

theorem factorial_rayleigh (p : ℕ → ℕ) {t : ℝ} (pt : 0 < t)
    (prime : ∀ᶠ n in atTop, (p n).Prime) (grow : Tendsto p atTop atTop)
    (many : Tendsto (fun n => factorialMass (p n)) atTop atTop)
    (diffuse : Tendsto (fun n => (largestExcess (p n) : ℝ)/Real.sqrt (factorialMass (p n))) atTop (𝓝 0)) :
    Tendsto (fun n => tail (p n) t) atTop (𝓝 (Real.exp (-(t^2)/2))) := by
  obtain ⟨hg,hs,hf,rate⟩ := intrinsic_parameters p pt prime grow many
  apply fixed_rayleigh (fun n => Ico 1 (p n)) (fun n j => j.factorial%(p n))
      (fun n => intrinsicSize (p n) t) hg
    (by simpa only [Nat.card_Ico] using hf) (by simpa only [Nat.card_Ico] using hs)
    (by simpa only [Nat.card_Ico,factorialMass,sampleMass] using rate) (fun n => largestExcess (p n))
  · apply Eventually.of_forall
    intro n
    constructor
    · exact_mod_cast (zero_lt_one.trans_le (le_max_left _ _))
    · intro i hi
      exact_mod_cast ((le_sup hi).trans (le_max_right _ _))
  · have tend := diffuse.mul rate
    rw [zero_mul] at tend
    apply tend.congr'
    filter_upwards [many.eventually_gt_atTop 0] with n hn
    have hr : 0 < Real.sqrt (factorialMass (p n)) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    simp only [fraction,Nat.card_Ico]
    field_simp

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.uniform_mass_threshold
#print axioms Erdos478.FiberLogSurvival.factorial_rayleigh
