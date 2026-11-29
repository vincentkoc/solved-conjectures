import ThetaNumeratorPrefixDeletion
import ThetaSeparatedTriangleObstruction

/-! Small values of the canonical theta sum force negative mass with both a large numerator and a large aspect ratio. -/
namespace Arxiv.«2501.03234».ThetaInteriorSignObstruction
open Finset Filter Real ThetaBourgainGaraev ThetaSmallNumeratorMass ThetaNumeratorHeightScale
open ThetaSeparatedTriangleObstruction
noncomputable section

def aspect (p : ℕ) := width (1/32) p
def cutoff (c : ℝ) (p : ℕ) := ⌊exp (c*reach p)⌋₊

private theorem aspect_pos (p : ℕ) : 0<aspect p := by
  change 1≤⌊exp ((1/32)*ThetaTriangleAspectScale.root p)⌋₊
  apply (Nat.one_le_floor_iff _).mpr
  apply one_le_exp
  exact mul_nonneg (by norm_num) (sqrt_nonneg _)

theorem original (estimate : InitialSumEstimate) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤1/100*p*log (p:ℝ) → high p (aspect p) (cutoff c p)< -(1/4)*p*log (p:ℝ) := by
  obtain ⟨c,hc,hdel⟩ := ThetaNumeratorPrefixDeletion.uniform estimate (by norm_num : (0:ℝ)<1/12)
  refine ⟨c,hc,?_⟩
  filter_upwards [one_percent,hdel,ThetaNumeratorHeightScale.positive] with p h hlow hz
  intro hp ho hs
  let K := cutoff c p
  have hK : 0<K := (Nat.one_le_floor_iff _).mpr (one_le_exp (mul_nonneg hc.le hz.2.1.le))
  have h₀ : (K:ℝ)≤exp (c*reach p) := Nat.floor_le (exp_pos _).le
  have hk : log (K:ℝ)≤c*reach p := by simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr hK) h₀
  have hneg := h hp ho hs
  change ThetaContractedThetaRows.retained p (aspect p)<_ at hneg
  rw [decompose (aspect_pos p) p K] at hneg
  have hb := (abs_le.mp (hlow hp ho (aspect p) K (aspect_pos p) hK hk)).1
  change high p (aspect p) K<_
  linarith only [hneg,hb]

theorem growth (estimate : InitialSumEstimate) :
    ∃ c : ℝ,0<c ∧ ((∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
      -(1/4)*p*log (p:ℝ)≤high p (aspect p) (cutoff c p)) →
      ∀ n : ℕ,type_of% (conjecture_4_4 n)) := by
  obtain ⟨c,hc,h⟩ := original estimate
  refine ⟨c,hc,?_⟩
  intro H n
  have logtop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,H,logtop.eventually_gt_atTop (100*(n:ℝ))] with p hi hb hl
  intro hp ho
  have hS : 1/100*p*log (p:ℝ)<(S p:ℝ) := lt_of_not_ge (fun he => (hi hp ho he).not_ge (hb hp ho))
  change 100*(n:ℝ)<log (p:ℝ) at hl
  have h₁ := mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hp.pos)
  exact_mod_cast (show (n:ℝ)*p < (S p:ℝ) by linarith only [hS,h₁])


theorem subcritical (estimate : InitialSumEstimate) {β : ℝ} (hβ : β<1/3) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) →
      ∀ K : ℕ,0<K → log (K:ℝ)≤(log (p:ℝ))^β →
        high p (aspect p) K< -(1/4)*p*log (p:ℝ) := by
  filter_upwards [one_percent,ThetaNumeratorPrefixDeletion.subcritical estimate (by norm_num : (0:ℝ)<1/12) hβ]
    with p h hlow
  intro hp ho hs K hK hk
  have hneg := h hp ho hs
  change ThetaContractedThetaRows.retained p (aspect p)<_ at hneg
  rw [decompose (aspect_pos p) p K] at hneg
  have hb := (abs_le.mp (hlow hp ho (aspect p) K (aspect_pos p) hK hk)).1
  linarith only [hneg,hb]

theorem fourth_root (estimate : InitialSumEstimate) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) →
      high p (aspect p) ⌊exp ((log (p:ℝ))^(1/4:ℝ))⌋₊< -(1/4)*p*log (p:ℝ) := by
  filter_upwards [subcritical estimate (by norm_num : (1/4:ℝ)<1/3)] with p H
  intro hp ho hs
  let z := (log (p:ℝ))^(1/4:ℝ)
  have hz : 0≤z := rpow_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) _
  have hK : 0<⌊exp z⌋₊ := (Nat.one_le_floor_iff _).mpr (one_le_exp hz)
  apply H hp ho hs _ hK
  simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr hK) (Nat.floor_le (exp_pos z).le)

#print axioms subcritical
#print axioms fourth_root

#print axioms original
#print axioms growth
end
end Arxiv.«2501.03234».ThetaInteriorSignObstruction
