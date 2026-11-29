import ThetaHardyPowerAnchors

/-! Matching double-pole order for the positive and negative prime moments near the linear exponent. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyDoublePole
open ThetaPoweredHardyBias ThetaHardyPowerTail ThetaSignedHardyPower
open ThetaExtremeHardyProgressions ThetaSignedExtremeSpectrum ThetaHardyExtremeCutoff
open ThetaExtremeHardyBias ThetaHardyPowerAnchors
open ThetaRowLabelPacking (cap)

lemma harmonic_growth : Tendsto (fun L : ℕ => (harmonic L : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun L : ℕ => log (L : ℝ))
  · intro L
    rcases eq_or_ne L 0 with rfl | h
    · simp
    · exact (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0 : ℝ)<L)
        (show (L : ℝ) ≤ L+1 by linarith)).trans (by simpa using log_add_one_le_harmonic L)
  · exact tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma hit {t : ℝ} (ht : 0<t) : ∃ L : ℕ, 0<L ∧ t≤(harmonic L : ℝ) ∧ (harmonic L : ℝ)≤t+1 := by
  classical
  obtain ⟨k,hk⟩ := (harmonic_growth.eventually_ge_atTop t).exists
  have hex : ∃ n : ℕ, t≤(harmonic n : ℝ) := ⟨k,hk⟩
  let L := Nat.find hex
  have hl : t≤(harmonic L : ℝ) := Nat.find_spec hex
  have hne : L≠0 := by intro h;rw [h] at hl;simp at hl;linarith
  refine ⟨L,Nat.pos_of_ne_zero hne,hl,?_⟩
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hn : j < Nat.find hex := by change j<L;omega
  have hs := lt_of_not_ge (Nat.find_min hex hn)
  rw [hj,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
  have h₁ : 1 ≤ (↑(j+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1≤j+1)
  have h₂ := inv_anti₀ zero_lt_one h₁
  linarith only [hs,show (↑(j+1 : ℕ) : ℝ)⁻¹≤1 by simpa using h₂]

lemma lower_at {L H : ℕ} (hl : 8≤(harmonic L : ℝ)) (hH : cap (2*L+1)≤H)
    {d : ℝ} (hd : 0≤d) (hsmall : d≤depth (cap (2*L+1))) :
    (harmonic L : ℝ)^2/144 ≤ coefficient H d := by
  let J := cap (2*L+1)
  have hJ : 0<J := ThetaRowLabelPacking.cap_pos (by omega)
  have hd' : 0≤depth J := inv_nonneg.mpr (by exact_mod_cast (harmonic_pos hJ.ne').le)
  apply (large_coefficient hl hH).trans
  rw [paired_sum H hd',paired_sum H hd]
  apply sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (nonneg hz)
  obtain ⟨u,b⟩ := z
  obtain ⟨hu,hb,_⟩ := ThetaPrimitiveHardyInjection.spec.mp hz
  have hw : 0<weight (u,b) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hu.1 hb.1))
  exact rpow_le_rpow_of_exponent_ge hw (ThetaHardyMellinApproximation.weight_le_one hz) hsmall

theorem class_order {d : ℝ} (hd : 0<d) (hsmall : d≤1/65536) :
    ∃ H : ℕ, 0<H ∧ ∀ neg : Bool, ∀ᶠ p : ℕ in atTop, p.Prime →
      p ≡ residue H neg [MOD modulus H] → p%8=1 ∧
      d⁻¹^2/10368 < if neg then -moment p d else moment p d := by
  let t := d⁻¹
  have ht : (65536:ℝ) ≤ t := by
    change 65536≤d⁻¹
    rw [le_inv_comm₀ (by norm_num) hd]
    norm_num at hsmall ⊢
    exact hsmall
  obtain ⟨L,hpos,hl,hu⟩ := hit (by linarith only [ht] : 0<t/6)
  let J := cap (2*L+1)
  have hJ : 0<J := ThetaRowLabelPacking.cap_pos (by omega)
  have hh := ThetaExtremeHardySigns.cutoff_height hpos
  change (harmonic J : ℝ) ≤ _ at hh
  have hJpos : 0<(harmonic J : ℝ) := by exact_mod_cast harmonic_pos hJ.ne'
  have hcomp : d≤depth J := by
    unfold depth
    rw [le_inv_comm₀ hd hJpos]
    change _ ≤ t
    linarith only [hu,hh,ht]
  obtain ⟨K,hK⟩ := approximation hd (by norm_num : (0:ℝ)<1)
  let H := max K J
  have hH : 0<H := hJ.trans_le (le_max_right ..)
  have hlow := lower_at (L:=L) (by linarith only [ht,hl]) (le_max_right K J) hd.le hcomp
  have hanc := simple_pole hH hd
  rw [one_div] at hanc
  change anchor H d≤1+t at hanc
  have hsq := pow_le_pow_left₀ (by linarith only [ht] : 0≤t/6) hl 2
  have hpoly := mul_nonneg (by linarith only [ht] : 0≤t-65536) (by linarith only [ht] : 0≤t)
  change (harmonic L : ℝ)^2/144 ≤ coefficient H d at hlow
  refine ⟨H,hH,?_⟩
  intro neg
  filter_upwards [hK H (le_max_left ..),eventually_eligible hH] with p hh he hp hc
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h8,hr⟩ := classes hc
  have ho : p%2=1 := by omega
  have ha := hh hp ho
  have hs := reflect ho he neg hr d
  refine ⟨h8,?_⟩
  change t^2/10368 < _
  cases neg <;> simp only [if_true,Bool.false_eq_true,if_false] at hs ⊢ <;>
    nlinarith only [(abs_lt.mp ha).1,(abs_lt.mp ha).2,hs,hanc,hlow,hsq,hpoly,ht]

theorem upper_model {p H : ℕ} [Fact p.Prime] (hH : 0<H) {d : ℝ} (hd : 0<d) :
    |model p H d| ≤ (1+1/d)^2 := by
  let f (u : ℕ) : ℝ := (u : ℝ)^(-(1+d))
  have hrect : labels H ⊆ Icc 1 H ×ˢ Icc 1 H := filter_subset _ _
  have hs : ∑ z ∈ labels H, weight z^(1+d) ≤ (1+1/d)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hrect (fun z _ _ => rpow_nonneg (weight_nonneg _) _)).trans
    have hsep (u b : ℕ) : weight (u,b)^(1+d)=f u*f b := by
      change (1/(↑(u*b : ℕ) : ℝ))^(1+d)=_
      rw [one_div,inv_rpow (Nat.cast_nonneg _),Nat.cast_mul,
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),mul_inv_rev]
      simp only [f,rpow_neg (Nat.cast_nonneg _)]
      ring
    rw [sum_product]
    simp_rw [hsep,← mul_sum]
    rw [← sum_mul,← sq]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _)) (partial_bound hH hd) 2
  apply (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) hs)
  intro z _
  rw [abs_mul,abs_of_nonneg (rpow_nonneg (weight_nonneg _) _)]
  unfold ThetaDiagonal.sign
  split_ifs <;> norm_num

theorem upper {d ε : ℝ} (hd : 0<d) (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime → p%2=1 → |moment p d| < (1+1/d)^2+ε := by
  obtain ⟨K,hK⟩ := approximation hd hε
  filter_upwards [hK (K+1) (by omega)] with p hh hp ho
  let : Fact p.Prime := ⟨hp⟩
  have he := hh hp ho
  have hbound := upper_model (p:=p) (H:=K+1) (by omega) hd
  have ht := abs_sub_le (moment p d) (model p (K+1) d) 0
  simp only [sub_zero] at ht
  linarith only [ht,he,hbound]

#print axioms upper
#print axioms lower_at
#print axioms class_order
end Arxiv.«2501.03234».ThetaHardyDoublePole
