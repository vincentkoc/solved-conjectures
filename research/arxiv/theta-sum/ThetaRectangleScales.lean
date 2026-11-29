import ThetaHorizontalBlockMoment
import ThetaReciprocalCutoff

/-! Power-scale cutoffs and subpower losses for the rectangular truncation. -/
namespace Arxiv.«2501.03234».ThetaRectangleScales
open Real Filter ThetaReciprocalCutoff ThetaHorizontalBlockMoment
noncomputable section

theorem radius {p : ℕ} (hp : 1<p) {a : ℝ} (ha : 0≤a) (ha' : a<1) :
    cutoff p a≤p/2 ∧ (cutoff p a:ℝ)≤(p:ℝ)^a ∧ (p:ℝ)^a≤2*(cutoff p a:ℝ)+1 := by
  let n := ⌊(p:ℝ)^a⌋₊
  have hp' : 1<(p:ℝ) := by exact_mod_cast hp
  have hl : (n:ℝ)≤(p:ℝ)^a := Nat.floor_le (by positivity)
  have hh : (p:ℝ)^a<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have h₁ : 1≤n := (Nat.one_le_floor_iff _).mpr (one_le_rpow hp'.le ha)
  have h₂ : n<p := by exact_mod_cast hl.trans_lt (rpow_lt_self_of_one_lt hp' ha')
  change (n+1)/2≤p/2 ∧ (((n+1)/2:ℕ):ℝ)≤_ ∧ _≤2*((((n+1)/2:ℕ):ℝ))+1
  exact ⟨by omega,le_trans (by exact_mod_cast (show (n+1)/2≤n by omega)) hl,
    hh.le.trans (by exact_mod_cast (show n+1≤2*((n+1)/2)+1 by omega))⟩

theorem losses {s : ℝ} (hs : 0<s) :
    ∀ᶠ p : ℕ in atTop, 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s ∧ (divisorMax p:ℝ)≤(p:ℝ)^s := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hpow := (tendsto_rpow_atTop (show 0<s/2 by linarith)).comp ht
  obtain ⟨C,_,hC⟩ := divisor_max_le (show 0<s/2 by linarith)
  have hlog := ht.eventually ((isLittleO_log_rpow_atTop (show 0<s/2 by linarith)).bound zero_lt_one)
  filter_upwards [hpow.eventually_ge_atTop C,hpow.eventually_ge_atTop 3,hlog,eventually_ge_atTop (4:ℕ)] with p hpc hp3 hlog hp
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  change C≤(p:ℝ)^(s/2) at hpc
  change 3≤(p:ℝ)^(s/2) at hp3
  have hl : log (p:ℝ)≤(p:ℝ)^(s/2) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hp'.le _),one_mul] using hlog
  have hh := harmonic_le_one_add_log (p/2)
  have hm : log ((p/2:ℕ):ℝ)≤log (p:ℝ) := log_le_log (by exact_mod_cast (show 0<p/2 by omega)) (by exact_mod_cast Nat.div_le_self p 2)
  rw [show s=s/2+s/2 by ring,rpow_add hp']
  exact ⟨by nlinarith only [hh,hm,hl,hp3,mul_nonneg (sub_nonneg.mpr hp3) (rpow_nonneg hp'.le (s/2))],
    (hC p (by omega)).trans (mul_le_mul_of_nonneg_right hpc (rpow_nonneg hp'.le _))⟩

theorem cells {p : ℕ} (hp : 1<p) {a b : ℝ} (ha : 0≤a) (ha' : a<1) (hb : 0≤b) (hb' : b<1) :
    ((cutoff p a*cutoff p b:ℕ):ℝ)≤(p:ℝ)^(a+b) := by
  rw [Nat.cast_mul,rpow_add (by exact_mod_cast (show 0<p by omega) : 0<(p:ℝ))]
  exact mul_le_mul (radius hp ha ha').2.1 (radius hp hb hb').2.1 (Nat.cast_nonneg _) (by positivity)

#print axioms losses
#print axioms cells
end
end Arxiv.«2501.03234».ThetaRectangleScales
