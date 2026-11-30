import Green39ProgressionBudgetRegimes
import Green39ExactDirectionTail

/-! # Fixed-size tail estimates on the prime filter -/

open Finset Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39ProgressionBudgetRegimes Green39AdaptiveProgressionFraction
open Green39IndependentSliceProbability Green39DirectionScale Green39GapWindowScale
open Green39CouponWindowScale Green39ExactDirectionTail
open scoped Classical Pointwise

namespace Green39PrimeDirectionTails

noncomputable def width (γ c : ℝ) (p : Prime) := length (Green39ProgressionBudgetRegimes.level γ c) (K p)
noncomputable def r (γ c z : ℝ) (p : Prime) := intensity (Green39ProgressionBudgetRegimes.level γ c) z p
noncomputable def centre (γ c z : ℝ) (p : Prime) := exp (-r γ c z p)

noncomputable def selected (γ c : ℝ) (x : Prime → ℝ) (p : Prime) : ℝ :=
  let : Fact p.val.Prime := ⟨p.property⟩
  chance (fun A : Finset (ZMod p.val) => x p≤covers (width γ c p) A) (K p)

theorem unit (γ c : ℝ) (x : Prime → ℝ) (p : Prime) : 0 ≤ selected γ c x p ∧ selected γ c x p≤1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let P := fun A : Finset (ZMod p.val) => x p≤covers (width γ c p) A
  have fit : K p≤Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
  have sum := Green39SharpAffineHoles.complement_chance fit P
  have nn : 0≤chance (fun A => ¬P A) (K p) := by unfold chance;positivity
  change 0≤chance P (K p) ∧ chance P (K p)≤1
  exact ⟨by unfold chance;positivity,by linarith only [sum,nn]⟩

theorem admissible {γ : ℝ} (small : γ≤1) (c z : ℝ) :
    ∀ᶠ p : Prime in atTop, 2≤J p ∧ width γ c p≤J p*K p ∧ width γ c p<p.val ∧ r γ c z p≤J p := by
  obtain ⟨v,hv⟩ : ∃ v : ℝ, Tendsto (fun p : Prime => r γ c z p/log (K p)) atTop (𝓝 v) := by
    rcases lt_or_eq_of_le small with lt|rfl
    · exact ⟨0,sublog lt c z⟩
    · exact ⟨_,by simpa only [r,Real.rpow_one] using intensity_ratio 1 c z⟩
  have h := hv.mul (log_small.comp sample_top)
  simp only [mul_zero] at h
  have ratio : Tendsto (fun p : Prime => r γ c z p/J p) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards [sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ))] with p pos
    change r γ c z p/log (K p)*(log (K p)/J p)=_
    field_simp
  filter_upwards [sample_top.eventually (budget γ c),cutoff_top.eventually_ge_atTop (2:ℕ),
    ratio.eventually_le_const (by norm_num : (0:ℝ)<1)] with p ⟨jm,km⟩ j2 le
  have jp : 0<(J p:ℝ) := by exact_mod_cast (show 0<J p by omega)
  exact ⟨j2,jm,km.trans_le (Nat.sqrt_le' _),by simpa using (div_le_iff₀ jp).mp le⟩

theorem lower_tail {γ : ℝ} (small : γ≤1) (c : ℝ) (x : Prime → ℝ)
    (gap : ∀ᶠ p : Prime in atTop,x p<centre γ c (-1) p) :
    ∀ᶠ p : Prime in atTop, 1-selected γ c x p≤
      166/((J p:ℝ)^2*(centre γ c (-1) p-x p)^2)+16/(J p:ℝ)^6 := by
  filter_upwards [admissible small c (-1),gap] with p ⟨large,budget,room,bound⟩ sep
  let : Fact p.val.Prime := ⟨p.property⟩
  exact below (k:=p.val.sqrt) rfl large room budget (x p) sep bound

theorem upper_tail {γ : ℝ} (small : γ≤1) (c : ℝ) (x : Prime → ℝ)
    (gap : ∀ᶠ p : Prime in atTop,centre γ c 1 p<x p) :
    ∀ᶠ p : Prime in atTop, selected γ c x p≤
      166/((J p:ℝ)^2*(x p-centre γ c 1 p)^2)+16/(J p:ℝ)^6 := by
  filter_upwards [admissible small c 1,gap] with p ⟨large,budget,room,bound⟩ sep
  let : Fact p.val.Prime := ⟨p.property⟩
  exact above (k:=p.val.sqrt) rfl large room budget (x p) sep bound

#print axioms admissible
#print axioms lower_tail
#print axioms upper_tail

end Green39PrimeDirectionTails
