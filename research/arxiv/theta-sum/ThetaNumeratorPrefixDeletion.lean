import ThetaSmallNumeratorMass
import ThetaNumeratorHeightScale

/-! Quantitative deletion of an initially growing range of numerator indices, uniformly in the aspect. -/
namespace Arxiv.«2501.03234».ThetaNumeratorPrefixDeletion
open Finset Real Filter ThetaSmallNumeratorMass ThetaNumeratorHeightScale ThetaUniformNumeratorColumns
open ThetaBourgainGaraev
noncomputable section

private theorem harmonic_cap (p K : ℕ) : (harmonic (min K (p/2)):ℝ)≤1+log (K:ℝ) := by
  apply le_trans _ (harmonic_le_one_add_log K)
  exact_mod_cast (show harmonic (min K (p/2))≤harmonic K by
    unfold harmonic;exact sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left ..)) (fun _ _ _ => by positivity))

theorem uniform (estimate : InitialSumEstimate) {δ : ℝ} (hδ : 0<δ) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
      ∀ Y K : ℕ,0<Y → 0<K → log (K:ℝ)≤c*reach p → |low p Y K|≤δ*p*log p := by
  obtain ⟨A,hA,h⟩ := ThetaSmallNumeratorMass.uniform estimate
  let c := δ/(4*A)
  have hc : 0<c := by dsimp [c];positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [h,ThetaNumeratorHeightScale.positive,ThetaNumeratorHeightScale.top.eventually_ge_atTop (1/c)]
    with p H hpz ht
  intro hp ho Y K hY _ hk
  have h₁ : 1≤c*reach p := by simpa only [mul_comm] using (div_le_iff₀ hc).mp ht
  have hh : (harmonic (min K (p/2)):ℝ)≤2*c*reach p := by
    linarith only [harmonic_cap p K,hk,h₁]
  apply (H hp ho Y K hY).trans
  apply (mul_le_mul_of_nonneg_left hh (show 0≤2*(p:ℝ)*A*cost p by have := hpz.1;positivity)).trans_eq
  rw [←hpz.2.2]
  dsimp [c];field_simp;ring

theorem subcritical (estimate : InitialSumEstimate) {δ β : ℝ} (hδ : 0<δ) (hβ : β<1/3) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y K : ℕ,0<Y → 0<K →
    log (K:ℝ)≤(log (p:ℝ))^β → |low p Y K|≤δ*p*log p := by
  obtain ⟨c,hc,hw⟩ := uniform estimate hδ
  filter_upwards [hw,dominates hβ hc] with p h ht
  intro hp ho Y K hY hK hk
  exact h hp ho Y K hY hK (hk.trans ht)

#print axioms uniform
#print axioms subcritical
end
end Arxiv.«2501.03234».ThetaNumeratorPrefixDeletion
