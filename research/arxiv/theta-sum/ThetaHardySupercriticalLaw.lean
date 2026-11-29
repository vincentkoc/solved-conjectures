import ThetaHardyCrossoverCounts
import ThetaHardyOrderOfLimits

/-! The centered supercritical prediction error over p≤X has an exponential tail with rate two in every reduced class. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardySupercriticalLaw
open ThetaHardyCrossoverCounts ThetaHardyDegreeScale ThetaHardySupercriticalWindow ThetaPrimeCutoffDilation
open ThetaPrimeDensity ThetaNaturalPrimeMeans

lemma le_one (q r : ℕ) (d : ℝ) (k X : ℕ) (t : ℝ) : frequency q r d k X t≤1 := by
  have h : (selected q r d k X t).card≤count q r X := by
    apply card_le_card
    intro p hp
    obtain ⟨hm,hr,_⟩ := mem_selectedSet.mp hp
    exact mem_selectedSet.mpr ⟨hm,hr⟩
  exact div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem parameter (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) {k : ℕ → ℕ} (h : Tendsto (fun X => ratio d (k X) X) atTop atTop)
    {u : ℝ} (hu0 : 0<u) :
    Tendsto (fun X => frequency q r d (k X) X (threshold u)) atTop (𝓝 (min 1 u)) := by
  have W := vanishes hd h
  have tiny : Tendsto (fun X => 1/(count q r X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (count_grows hAP hq hr hu)
  have K : ∀ᶠ X : ℕ in atTop,0<k X := by
    filter_upwards [h.eventually_gt_atTop 0] with X hx
    by_contra hs
    change 0<(k X:ℝ)/(X:ℝ)^d at hx
    rw [Nat.eq_zero_of_not_pos hs,Nat.cast_zero,zero_div] at hx
    exact lt_irrefl _ hx
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨a,ha₀,ha₁⟩ := exists_between (max_lt (lt_min zero_lt_one hu0) hc)
    have ap : 0<a := (le_max_left ..).trans_lt ha₀
    have au := ha₁.trans_le (min_le_right 1 u)
    have A := (ThetaPrimeCutoffDilation.classes hAP hq hr hu ap).sub tiny
    rw [sub_zero] at A
    filter_upwards [A.eventually_const_lt ((le_max_right ..).trans_lt ha₀),
      W.eventually_lt_const (sub_pos.mpr (threshold_lt ap au)),K,eventually_gt_atTop 0] with X hc hw hk hx
    apply hc.trans_le
    have v := lower (q:=q) (r:=r) hd ap au (ha₁.le.trans (min_le_left ..)) hk hx hw
    change (count q r (scale a X):ℝ)/count q r X-1/count q r X≤_
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_iff_le_add.mpr (by exact_mod_cast v)
  · intro c hc
    by_cases h₁ : 1≤u
    · rw [min_eq_left h₁] at hc
      exact Eventually.of_forall (fun X => (le_one q r d (k X) X (threshold u)).trans_lt hc)
    rw [min_eq_right (le_of_not_ge h₁)] at hc
    obtain ⟨b,hu₁,hb⟩ := exists_between hc
    have bp := hu0.trans hu₁
    have B := (ThetaPrimeCutoffDilation.classes hAP hq hr hu bp).add tiny
    rw [add_zero] at B
    filter_upwards [B.eventually_lt_const hb,W.eventually_lt_const (sub_pos.mpr (threshold_lt hu0 hu₁)),
      K,eventually_gt_atTop 0] with X hc hw hk hx
    apply lt_of_le_of_lt _ hc
    have v := upper (q:=q) (r:=r) hd bp hk hx hw
    change _≤(count q r (scale b X):ℝ)/count q r X+1/count q r X
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast v

theorem original (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) {k : ℕ → ℕ} (h : Tendsto (fun X => ratio d (k X) X) atTop atTop)
    (t : ℝ) : Tendsto (fun X => frequency q r d (k X) X t) atTop (𝓝 (min 1 (exp (-2*t)))) := by
  have H := parameter hAP hq hr hu hd h (u:=exp (-2*t)) (exp_pos _)
  rwa [show threshold (exp (-2*t))=t by unfold threshold;rw [log_exp];ring] at H

#print axioms parameter
#print axioms original
end Arxiv.«2501.03234».ThetaHardySupercriticalLaw
