import ThetaAspectUniformApproximation

/-! Cost and precision of the rational cone model using the elementary reciprocal-sum bound. -/
namespace Arxiv.«2501.03234».ThetaAspectPowerBudget
open Finset Real Filter ThetaRectangleScales ThetaReciprocalCutoff ThetaHorizontalBlockMoment
open ThetaAspectUniformApproximation
noncomputable section

private theorem harmonic_le {m n : ℕ} (h : m≤n) : (harmonic m:ℝ)≤harmonic n := by
  exact_mod_cast (show harmonic m≤harmonic n by
    unfold harmonic
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity))

theorem power {p Y : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y) {e a b s : ℝ}
    (ha : 0≤a) (ha' : a<1) (hb : 0≤b) (hb' : b<1)
    (hH : 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s) (hD : (divisorMax p:ℝ)≤(p:ℝ)^s)
    (hk : ∀ x y : ZMod p,y≠0 → ‖kloosterman x y‖≤2*(p:ℝ)^e) :
    |residual p Y (cutoff p a) (cutoff p b)|≤
      8*(p:ℝ)^(e+3*s-a)+16*(p:ℝ)^(3*s-b)+4*(p:ℝ)^(2*a+s-2) := by
  have hprime := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hprime.pos
  obtain ⟨hJ,hJ₁,hJ₂⟩ := radius hprime.one_lt ha ha'
  obtain ⟨hK,hK₁,hK₂⟩ := radius hprime.one_lt hb hb'
  let H := (harmonic (p/2):ℝ)
  have hH₀ : 0≤H := by dsimp [H,harmonic];positivity
  have hH₁ : H≤(p:ℝ)^s := by linarith only [hH]
  have hk₀ : 0≤(harmonic (cutoff p b):ℝ) := by unfold harmonic;positivity
  have hhK := (harmonic_le hK).trans hH₁
  have hB : kernelDiscrepancy p (2*(p:ℝ)^e)≤4*(p:ℝ)^e*((p:ℝ)^s)^2 := by
    unfold kernelDiscrepancy
    change 2*(2*(p:ℝ)^e)*(1+H)^2≤_
    rw [show 2*(2*(p:ℝ)^e)=4*(p:ℝ)^e by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH 2) (by positivity)
  apply (finite hp hY hJ (K:=cutoff p b) (by positivity) hk).trans
  calc _ ≤ 2*(4*(p:ℝ)^e*((p:ℝ)^s)^2)*(p:ℝ)^s/(p:ℝ)^a +
      4*(p:ℝ)^s*(2*(p:ℝ)^s)^2/(p:ℝ)^b +
      4*((p:ℝ)^a)^2*(p:ℝ)^s/(p:ℝ)^2 := by gcongr
       _ = _ := by
         have h₃ : (p:ℝ)^(3*s)=((p:ℝ)^s)^(3:ℕ) := by
           rw [show 3*s=s*(3:ℕ) by push_cast;ring,rpow_mul hp'.le,rpow_natCast]
         have h₂ : (p:ℝ)^(2*a)=((p:ℝ)^a)^(2:ℕ) := by
           rw [show 2*a=a*(2:ℕ) by push_cast;ring,rpow_mul hp'.le,rpow_natCast]
         have hsq : (p:ℝ)^(2:ℝ)=(p:ℝ)^(2:ℕ) := by norm_num
         rw [rpow_sub hp',rpow_add hp',rpow_sub hp',rpow_sub hp',rpow_add hp',h₂,h₃,hsq]
         ring

#print axioms power
end
end Arxiv.«2501.03234».ThetaAspectPowerBudget
