import ThetaHardyCutoffVariation

/-! One integrable cubic majorant bounds the scaled errors of all raw product cutoffs simultaneously. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyMaximalCutoff
open ThetaHardyProductIncrements ThetaHardyCutoffEnergy ThetaHardyCutoffVariation ThetaHardyEndpointPowerSaving
open ThetaHardyEndpointDenominators ThetaHardyHyperbolicEndpoint ThetaProfiniteUnits

lemma telescope {b C : ℝ} (hb : 0<b) {x : G}
    (h : ∀ i,scale b i*|val (i+1) x-val i x|≤C*cost (index b) i x) {n m : ℕ} (hm : n≤ m) :
    scale b n*(val n x-val m x)≤C*∑ i∈Ico n m,cost (index b) i x := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have sn : 0≤ scale b n := by unfold scale;positivity
    have c : scale b n≤ scale b m := rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hm) (by positivity)
    have d : scale b n*(val m x-val (m+1) x)≤C*cost (index b) m x := by
      apply (mul_le_mul_of_nonneg_left (le_abs_self _) sn).trans
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans (h m)
    rw [sum_Ico_succ_top hm,mul_add]
    linarith only [d,ih]

lemma subsequence : ∃ ns : ℕ → ℕ,StrictMono ns ∧ ∀ᵐ x ∂haar,
    Tendsto (fun i => val (ns i) x) atTop (𝓝 0) := by
  obtain ⟨ns,hs,lim⟩ := (tendstoInMeasure_of_tendsto_Lp (ThetaHardyHyperbolicEndpoint.limit.comp
    (tendsto_add_atTop_nat 1))).exists_seq_tendsto_ae
  refine ⟨ns,hs,?_⟩
  filter_upwards [lim,ae_all_iff.mpr equals] with x hx hr
  have L : Tendsto (fun i => raw (ns i+1) x) atTop (𝓝 (endpoint x)) := by
    simpa only [Function.comp_apply,hr] using hx
  simpa only [ThetaHardyCutoffVariation.val,err,sub_self,abs_zero,zero_pow (by decide : 3≠0)] using ((L.sub_const (endpoint x)).abs.pow 3)

theorem maximal {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) :
    ∃ B : G → ℝ,Integrable B haar ∧ (∀ x,0≤B x) ∧
      ∀ᵐ x ∂haar,∀ n,scale b n*val n x≤B x := by
  obtain ⟨C,hC,H⟩ := ThetaHardyCutoffVariation.step hb h
  obtain ⟨hi,hs⟩ := majorant (admissible h)
  obtain ⟨ns,hn,hL⟩ := subsequence
  refine ⟨fun x => C*∑' i,cost (index b) i x,hi.const_mul _,fun x => mul_nonneg hC.le
    (tsum_nonneg (fun i => positive ..)),?_⟩
  filter_upwards [hs,hL] with x hx hl
  intro n
  have L := ((hl.const_sub (val n x)).const_mul (scale b n))
  rw [sub_zero] at L
  apply le_of_tendsto L
  filter_upwards [hn.tendsto_atTop.eventually_ge_atTop n] with i hni
  exact (telescope hb (fun j => H j x) hni).trans (mul_le_mul_of_nonneg_left
    (hx.sum_le_tsum _ (fun j _ => positive ..)) hC.le)

#print axioms subsequence
#print axioms maximal
end Arxiv.«2501.03234».ThetaHardyMaximalCutoff
