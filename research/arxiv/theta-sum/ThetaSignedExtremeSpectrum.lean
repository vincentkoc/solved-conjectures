import ThetaPrimitiveHardyInjection
import ThetaCotangentTriangle

/-! Signed extreme-row sums and the arithmetic signs on the two unit classes. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaSignedExtremeSpectrum
open ThetaPrimitiveHardyInjection ThetaHardyExtremeCutoff ThetaExtremeHardyLabels
open ThetaRationalRows (row)
open ThetaCotangentTriangle (quotientSign reciprocalSign quotient_eq_reciprocal_of_not_dvd)
open ThetaDiagonal (rep sign)

def weight (z : ℕ × ℕ) : ℝ := 1/(z.1*z.2 : ℕ)
def score (p H : ℕ) [Fact p.Prime] : ℝ :=
  ∑ z ∈ labels H, (sign (slope p z.1 z.2) : ℝ)*weight z
def observed (p H : ℕ) : ℝ := ∑ h ∈ extreme p H, (S' h p : ℝ)
def parity (u b : ℕ) : ℝ := if (u%b)%2=1 then 1 else -1
def plus (z : ℕ × ℕ) : ℝ := if z.2=1 then 1 else parity z.1 z.2
def regular (p H : ℕ) (neg : Bool) : Prop := ∀ b ∈ Icc 1 H, b%2=1 →
  (p : ZMod b) = if neg then -1 else 1

lemma weight_nonneg (z : ℕ × ℕ) : 0 ≤ weight z := by unfold weight; positivity

theorem approximation {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H) :
    |observed p H-(p : ℝ)*score p H| ≤ (H : ℝ)^2*(H+1) := by
  unfold observed score
  rw [exact_set hp hH,sum_image (injective hH),mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hHp := hH.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  calc
    _ ≤ ∑ _z ∈ labels H, ((H : ℝ)+1) := by
      apply sum_le_sum
      rintro ⟨u,b⟩ hz
      obtain ⟨hu,hb,hou,hob,hc,hq⟩ := spec.mp hz
      have he := ThetaRationalRowApproximation.row_error hou hob hc hp (unit p u) (unit p b)
        (unit_coe hu.1 (hu.2.trans_lt hHp)) (unit_coe hb.1 (hb.2.trans_lt hHp))
      change |(row (slope p u b) : ℝ)-(p : ℝ)/(u*b : ℕ)| ≤ _ at he
      have h := congrArg (fun i : ℤ => (i : ℝ)) (source_value hp (u,b))
      push_cast at h
      rw [h]
      let a : ℝ := sign (slope p u b)
      have hs : |a|=1 := by unfold a ThetaDiagonal.sign;split_ifs <;> norm_num
      change |a*(row (slope p u b) : ℝ)-(p : ℝ)*(a*weight (u,b))| ≤ _
      rw [show a*(row (slope p u b) : ℝ)-(p : ℝ)*(a*weight (u,b))=
        a*((row (slope p u b) : ℝ)-(p : ℝ)/(u*b : ℕ)) by unfold weight;dsimp;ring,
        abs_mul,hs,one_mul]
      exact he.trans (by exact_mod_cast Nat.succ_le_succ hq)
    _ ≤ _ := by
      have hc : (labels H).card ≤ H*H := (card_le_card (filter_subset _ _)).trans (by simp)
      simp only [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa [pow_two] using hc : (labels H).card ≤ H^2)) (by positivity)

theorem source_sign {p H u b : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    (hz : (u,b) ∈ labels H) (neg : Bool) (hr : regular p H neg) :
    (sign (slope p u b) : ℝ)=
      (if neg ∧ b≠1 then -plus (u,b) else plus (u,b)) := by
  obtain ⟨hu,hb,hou,hob,hc,_⟩ := spec.mp hz
  have hHp := hH.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have hup := hu.2.trans_lt hHp
  have hbp := hb.2.trans_lt hHp
  have hcoe : (slope p u b : ZMod p)=(u : ZMod p)/b := by
    unfold ThetaExtremeHardyLabels.slope
    rw [Units.val_div_eq_div_val,unit_coe hu.1 hup,unit_coe hb.1 hbp]
  have he : sign (slope p u b)=quotientSign p b u := by unfold ThetaDiagonal.sign rep quotientSign;rw [hcoe]
  rw [he]
  by_cases hb₁ : b=1
  · subst b
    simp [quotientSign,plus,ZMod.val_natCast_of_lt hup,hou]
  · have hd : ¬b∣u := by
      intro h
      have := Nat.gcd_eq_right h
      omega
    rw [quotient_eq_reciprocal_of_not_dvd hp hob hou hd hbp hup]
    have hmod := hr b (mem_Icc.mpr hb) hob
    unfold reciprocalSign plus parity
    have hb0 : 0<b := hb.1
    let : NeZero b := ⟨hb0.ne'⟩
    have hn : (u : ZMod b)≠0 := fun he => hd ((ZMod.natCast_eq_zero_iff u b).mp he)
    cases neg with
    | false =>
      simp only [Bool.false_eq_true,if_false] at hmod
      simp [hmod,hb₁,ZMod.val_natCast]
    | true =>
      simp only [if_true] at hmod
      simp only [hmod,ZMod.inv_neg_one,mul_neg,mul_one, true_and,
        if_neg hb₁,if_pos hb₁]
      let : NeZero (u : ZMod b) := ⟨hn⟩
      rw [ZMod.val_neg_of_ne_zero,ZMod.val_natCast]
      have hl := Nat.mod_lt u hb0
      split_ifs <;> norm_num <;> omega

#print axioms approximation
#print axioms source_sign
end Arxiv.«2501.03234».ThetaSignedExtremeSpectrum
