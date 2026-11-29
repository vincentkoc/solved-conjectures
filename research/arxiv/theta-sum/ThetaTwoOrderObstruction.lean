import ThetaPrimeCoordinateBudget

/-! A small canonical theta sum forces negative mass on pairs having large-order prime factors on both axes. -/
namespace Arxiv.«2501.03234».ThetaTwoOrderObstruction
open Finset Filter Real ThetaBourgainGaraev ThetaBoundedOrderPrimes ThetaTwoOrderScales
open ThetaRemainingNegativeRows (outside)
open ThetaCoordinateRestriction (mass)
open ThetaSeparatedTriangleObstruction (width one_percent)
noncomputable section

def restricted (p U V : ℕ) := mass p (width (1/32) p) (outside p (bad p U)) (outside p (bad p V))

private theorem mono {p h H : ℕ} (hh : h≤H) : bad p h⊆bad p H := by
  intro q hq
  obtain ⟨d,hd,hq⟩ := mem_biUnion.mp hq
  exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hh⟩,hq⟩

theorem original (estimate : InitialSumEstimate) : ∃ c : ℝ,0<c ∧ ∀ᶠ p : ℕ in atTop,
    p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) →
    ∀ U≤rowHeight p,∀ V≤colHeight c p,restricted p U V< -(13/48)*p*log (p:ℝ) := by
  obtain ⟨c,hc,hu⟩ := ThetaPrimeCoordinateBudget.uniform estimate
  refine ⟨c,hc,?_⟩
  filter_upwards [hu,one_percent,ThetaTwoOrderScales.row,ThetaTwoOrderScales.col hc] with p h hneg hr hq
  intro hp ho hs U hU V hV
  have hY : 0<width (1/32) p := (Nat.one_le_floor_iff _).mpr (one_le_exp
    (mul_nonneg (by norm_num) (sqrt_nonneg _)))
  have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
  have hD := (abs_le.mp (h hp ho _ hY (bad p U) (bad p V)
    (fun _ h => prime h) (fun _ h => prime h)
    ((Nat.cast_le.mpr (card_le_card (mono hU))).trans hr)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (mono hV))) hl).trans hq.2.2.1))).1
  have hS := hneg hp ho hs
  change ThetaContractedThetaRows.retained p (width (1/32) p)<_ at hS
  unfold restricted
  nlinarith only [hS,hD,mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) hl]

theorem fourth_root (estimate : InitialSumEstimate) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) →
      restricted p (rowHeight p) ⌊exp ((log (p:ℝ))^(1/4:ℝ))⌋₊< -(13/48)*p*log (p:ℝ) := by
  obtain ⟨c,hc,H⟩ := original estimate
  filter_upwards [H,ThetaNumeratorHeightScale.dominates (b:=1/4) (c:=c/4)
    (by norm_num) (by positivity)] with p h hb
  intro hp ho hs
  apply h hp ho hs _ le_rfl
  apply Nat.floor_le_floor
  apply exp_le_exp.mpr
  linarith only [hb]

theorem growth (estimate : InitialSumEstimate)
    (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
      -(13/48)*p*log (p:ℝ)≤restricted p (rowHeight p) ⌊exp ((log (p:ℝ))^(1/4:ℝ))⌋₊)
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fourth_root estimate,H,ht.eventually_gt_atTop (100*(n:ℝ))] with p h₁ h₂ hlog
  intro hp ho
  have hS : 1/100*p*log (p:ℝ)<(S p:ℝ) := lt_of_not_ge (fun he => (h₁ hp ho he).not_ge (h₂ hp ho))
  change 100*(n:ℝ)<log (p:ℝ) at hlog
  have hp' := mul_lt_mul_of_pos_right hlog (Nat.cast_pos.mpr hp.pos)
  exact_mod_cast (show (n:ℝ)*p<(S p:ℝ) by linarith only [hS,hp'])

#print axioms original
#print axioms fourth_root
#print axioms growth
end
end Arxiv.«2501.03234».ThetaTwoOrderObstruction
