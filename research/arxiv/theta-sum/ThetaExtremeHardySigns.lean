import ThetaExtremeHardyBias
import ThetaPairedRowBand

/-! Quantified opposite signs for the sum of all extreme rows on the two odd unit classes. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaExtremeHardySigns
open ThetaSignedExtremeSpectrum ThetaHardyExtremeCutoff ThetaExtremeHardyBias ThetaPrimitiveHardyInjection
open ThetaDiagonal (sign)
open ThetaExtremeHardyLabels (slope)
open ThetaRowLabelPacking (cap)

def anchors (H : ℕ) : ℝ := ∑ z ∈ (labels H).filter (fun z => z.2=1), weight z

theorem anchor_bound (H : ℕ) : anchors H ≤ (harmonic H : ℝ) := by
  let A := (labels H).filter (fun z => z.2=1)
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1) (A : Set (ℕ × ℕ)) := by
    rintro ⟨u,b⟩ h ⟨v,d⟩ h' h''
    have hb := (mem_filter.mp h).2
    have hd := (mem_filter.mp h').2
    exact Prod.ext h'' (hb.trans hd.symm)
  have hs : A.image Prod.fst ⊆ Icc 1 H := by
    intro u hu
    obtain ⟨⟨u,b⟩,hz,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr (spec.mp (mem_filter.mp hz).1).1
  have hh := ThetaPairedRowBand.harmonic_bound hs
  rw [sum_image hi] at hh
  unfold anchors
  apply le_trans (le_of_eq (sum_congr rfl ?_)) hh
  rintro ⟨u,b⟩ hz
  have h : b=1 := (mem_filter.mp hz).2
  simp [weight,h]

theorem class_score {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    (neg : Bool) (hr : regular p H neg) :
    score p H = if neg then 2*anchors H-bias H else bias H := by
  cases neg with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply sum_congr rfl
    rintro ⟨u,b⟩ hz
    rw [source_sign hp hH hz false hr]
    simp
  | true =>
    simp only [if_true]
    unfold anchors bias score
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨u,b⟩ hz
    rw [source_sign hp hH hz true hr]
    by_cases hb : b=1 <;> simp [hb,plus]
    ring

lemma cutoff_height {L : ℕ} (hL : 0<L) :
    (harmonic (cap (2*L+1)) : ℝ) ≤ 81+3*(harmonic L : ℝ) := by
  let K := 2*L+1
  have hK : K ≤ 3*L := by unfold K;omega
  have hcap : cap K ≤ 81*L^3 := by
    unfold cap
    calc
      _ ≤ (9*L)*(3*L)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hK 2)
      _ = _ := by ring
  have hr : (0 : ℝ)<L := Nat.cast_pos.mpr hL
  have hc : (0 : ℝ)<cap K := Nat.cast_pos.mpr (ThetaRowLabelPacking.cap_pos (by unfold K;omega))
  have hlog := log_le_log hc (by exact_mod_cast hcap : (cap K : ℝ) ≤ 81*L^3)
  rw [log_mul (by norm_num) (by positivity),log_pow] at hlog
  norm_num at hlog
  have hnum := log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<81)
  have hl := log_le_log hr (show (L : ℝ) ≤ (L : ℝ)+1 by linarith)
  have hg := log_add_one_le_harmonic L
  push_cast at hg
  change (harmonic (cap K) : ℝ) ≤ _
  linarith only [harmonic_le_one_add_log (cap K),hlog,hnum,hl,hg]

theorem quantitative {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hl : 0<L)
    (hL : 2048 ≤ (harmonic L : ℝ)) (hH : eligible p (cap (2*L+1)))
    (hsize : (cap (2*L+1))^2*(cap (2*L+1)+1) ≤ p)
    (neg : Bool) (hr : regular p (cap (2*L+1)) neg) :
    let W := observed p (cap (2*L+1))
    (p : ℝ)*(harmonic L : ℝ)^2/192 ≤ if neg then -W else W := by
  let H := cap (2*L+1)
  have hB := lower (by linarith only [hL] : 8 ≤ (harmonic L : ℝ))
  have hA := (anchor_bound H).trans (cutoff_height hl)
  have he := approximation hp hH
  change |observed p H-(p : ℝ)*score p H| ≤ (H : ℝ)^2*(H+1) at he
  have hR : (H : ℝ)^2*(H+1) ≤ p := by exact_mod_cast hsize
  have hs := abs_le.mp (he.trans hR)
  have hC := class_score hp hH neg hr
  change score p H=_ at hC
  rw [hC] at hs
  change (harmonic L : ℝ)^2/48 ≤ bias H at hB
  have hpos : 0 ≤ (harmonic L : ℝ) := by linarith only [hL]
  have hsquare := mul_nonneg hpos (sub_nonneg.mpr hL)
  have hhigh : (harmonic L : ℝ)^2/192+1 ≤ bias H := by nlinarith only [hB,hsquare,hL]
  have hlow : (harmonic L : ℝ)^2/192+1 ≤ bias H-2*anchors H := by
    nlinarith only [hB,hA,hsquare,hL]
  have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true] at hs ⊢
  · change _ ≤ observed p H
    linarith only [hs.1,mul_le_mul_of_nonneg_left hhigh hpr]
  · change _ ≤ -observed p H
    linarith only [hs.2,mul_le_mul_of_nonneg_left hlow hpr]

#print axioms anchor_bound
#print axioms class_score
#print axioms quantitative
end Arxiv.«2501.03234».ThetaExtremeHardySigns
