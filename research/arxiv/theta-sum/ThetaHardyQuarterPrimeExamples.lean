import ThetaHardySharpQuarterLabels

/-! Prime progressions attaining the abundant sign, in the difficult class one modulo eight. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyQuarterPrimeExamples
open ThetaHardySharpQuarterLabels ThetaHardyExtremeCutoff ThetaExtremeHardyProgressions
open ThetaHardyThresholdSandwich ThetaHardySignedTailCounts ThetaExtremeHardyLabels
open ThetaPrimitiveHardyInjection ThetaSignedExtremeSpectrum

lemma inner_gap {p L : ℕ} (hL : 0<L) (he : eligible p (L+1)) :
    (p:ℝ)/(L+1:ℕ)+cost p<(p:ℝ)/L := by
  have h := he.2.2
  have hm : L*(L+1)≤(L+1+1)*(2*(L+1)+1) := Nat.mul_le_mul (by omega) (by omega)
  have prod := lt_of_le_of_lt (Nat.mul_le_mul_left (cost p) hm) h
  have r : (cost p:ℝ)*(L*((L:ℝ)+1))<p := by exact_mod_cast prod
  have pos : (0:ℝ)<L := Nat.cast_pos.mpr hL
  push_cast
  field_simp
  nlinarith only [r]

theorem in_regular_class (L : ℕ) (hL : 0<L) (neg : Bool) : ∃ p : ℕ, p.Prime ∧ p%8=1 ∧
    (L+1)^2≤p.sqrt ∧ eligible p L ∧ eligible p (L+1) ∧ regular p L neg := by
  have ha := (eventually_eligible hL).and (eventually_eligible (show 0<L+1 by omega))
  obtain ⟨T,hT⟩ := eventually_atTop.mp ha
  have m : modulus L≠0 := by
    have ho := product_odd L
    have hd : 0<oddProduct L := by omega
    unfold modulus
    positivity
  obtain ⟨p,hp,pr,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (max T (((L+1)^2)^2)) m (coprime L neg)
  obtain ⟨sp,hr⟩ := classes hc
  have hsm : (L+1)^2≤p.sqrt := Nat.le_sqrt.mpr (by have := le_max_right T (((L+1)^2)^2);nlinarith only [this,hp])
  obtain ⟨el,eh⟩ := hT p (le_trans (le_max_left ..) hp.le)
  exact ⟨p,pr,sp,hsm,el,eh,hr⟩

theorem prime (L : ℕ) (hL : 0<L) (neg : Bool) : ∃ p : ℕ, p.Prime ∧ p%8=1 ∧ (L+1)^2≤p.sqrt ∧
    3*((labels L).card:ℝ)-10*L-2≤4*(aboveSign p ((p:ℝ)/(L+1:ℕ)) neg).card := by
  obtain ⟨p,pr,sp,hsm,el,eh,hr⟩ := in_regular_class L hL neg
  let : Fact p.Prime := ⟨pr⟩
  have op : p%2=1 := by omega
  let A := abundant p L neg
  have mem : ∀ z∈A,z∈labels L ∧ ThetaHardyWedgeCounts.polarity p z=ThetaHardyQuarterLabels.signValue neg :=
    fun _ hz => common op el neg hr hz
  have inj := (injective el).mono (show (↑A:Set (ℕ × ℕ))⊆labels L from fun z hz => (mem z hz).1)
  have c := card_le_card (selected_set op el.2.1 (inner_gap hL eh) neg A mem)
  rw [card_image_of_injOn inj] at c
  exact ⟨p,pr,sp,hsm,(size pr (el.2.1.trans_lt (Nat.sqrt_lt_self pr.one_lt)) neg).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast c) (by norm_num))⟩

#print axioms prime
end Arxiv.«2501.03234».ThetaHardyQuarterPrimeExamples
