import ThetaHorizontalNarrowRows
import ThetaHorizontalSignalMargins
import ThetaHorizontalArbitraryDecay

/-! A small original prime theta sum forces a large wave among the rows outside rational arcs. -/
namespace Arxiv.«2501.03234».ThetaHorizontalPrimeMinorArcs
open Filter Real Finset ThetaAdditiveReciprocity ThetaHorizontalRationalArcs ThetaHorizontalTrimmedWave
open ThetaHorizontalNarrowRows ThetaHorizontalSignalMargins ThetaHorizontalCommonPeriod
open ThetaHorizontalShellSignal ThetaHorizontalWitness ThetaReciprocalResonance
noncomputable section

theorem original (A k₀ : ℕ) {a b β : ℝ} (ha : 0≤a) (hb : 0≤b) (hlo : 1/2+a+b<β) (hhi : β<1) : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤(p:ℝ)*log p/100 → ∃ k≥k₀,∃ N∈Icc (2^k) (2^(k+1)),∃ j : ℕ,
      let R := 2^(k+1)
      let Q := height a R
      window p N (1/8) ∧ 0<j ∧ j<p ∧ (j:ℝ)≤2199023255552*(N:ℝ)*(log N)^2 ∧
      (N:ℝ)/(268435456*log N*log (log N))<‖horizontal p N (j:ℤ)‖ ∧
      ((flagged p j R Q (height b R)).card:ℝ)≤3*(R:ℝ)^β ∧
      ‖horizontal p N (j:ℤ)‖/2<‖retained p N j Q (height b R)‖ ∧
      fraction k≤1/((2:ℝ)^k)^A ∧
      ∃ u∈classes k,(u:ZMod (period (2*2^k)))=(p:ZMod (period (2*2^k))) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (rows (512^2) ha hb hlo hhi)
  obtain ⟨K',hK'⟩ := eventually_atTop.mp (margin hhi)
  filter_upwards [ThetaHorizontalArbitraryDecay.prime (A:=A) (k₀:=max k₀ (max K K')),multiplier] with p h hm
  intro hp ho hS
  obtain ⟨k,hk,N,hN,hw,hs,hr,hfrac,hu⟩ := h hp ho hS
  obtain ⟨z,hz,hmag,hsig⟩ := hs
  let j := z.natAbs
  let R := 2^(k+1)
  let Q := height a R
  have he : R=2*2^k := by dsimp [R];rw [pow_succ,Nat.mul_comm]
  have hN' : N∈Icc (2^k) R := by simpa only [he] using hN
  have hj : 0<j := Int.natAbs_pos.mpr hz
  have hjcast : (j:ℝ)=|(z:ℝ)| := by dsimp [j];rw [Nat.cast_natAbs,Int.cast_abs]
  have hjmag := hjcast.le.trans hmag
  have hj' := hm N hw j hjmag
  have hsin : (N:ℝ)/(268435456*log N*log (log N))<‖horizontal p N (j:ℤ)‖ := by
    simpa only [j,ThetaHorizontalTable.norm_natAbs] using hsig
  have hk₁ : K≤k := (le_max_left K K').trans ((le_max_right ..).trans hk)
  have hk₂ : K'≤k := (le_max_right K K').trans ((le_max_right ..).trans hk)
  have hrp : R<p := he ▸ hr
  have hl := log_window hp hw (mem_Icc.mp hN').2
  have H := hK (k+1) (by omega) p j hp ho hrp hj hj' hl
  have H' := hK' k hk₂ N hN'
  have HH : 2*((flagged p j R Q (height b R)).card:ℝ)<‖horizontal p N (j:ℤ)‖ := by
    have hc : ((flagged p j R Q (height b R)).card:ℝ)≤3*((2:ℝ)^(k+1))^β := H
    linarith only [hc,H',hsin]
  refine ⟨k,(le_max_left ..).trans hk,N,hN',j,hw,hj,hj',hjmag,hsin,?_,
    half (mem_Icc.mp hN').2 HH,hfrac,hu⟩
  simpa only [R,Nat.cast_pow,Nat.cast_ofNat] using H

#print axioms original
end
end Arxiv.«2501.03234».ThetaHorizontalPrimeMinorArcs
