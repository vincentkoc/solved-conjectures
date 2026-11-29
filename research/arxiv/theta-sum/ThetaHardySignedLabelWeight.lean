import ThetaHardySharpQuarterLabels
import ThetaHardyTotalLabelWeight

/-! A uniform count discrepancy linear in the cutoff costs only a harmonic term in the reciprocal weight. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySignedLabelWeight
open ThetaHardyExtremeCutoff ThetaPrimitiveLayerMass ThetaHardyTotalLabelWeight ThetaHyperbolaLogMass
open ThetaHardyQuarterLabels ThetaHardyWedgeCounts ThetaHardySharpQuarterLabels

def indicator (p : ℕ) (neg : Bool) (z : ℕ × ℕ) : ℝ := if polarity p z=signValue neg then 1 else 0

lemma number_indicator (p H : ℕ) (neg : Bool) :
    number (indicator p neg) H=(((labels H).filter fun z => polarity p z=signValue neg).card:ℝ) := by
  simp [number,indicator]

lemma transfer {f : ℕ × ℕ → ℝ} {b : ℝ} {H : ℕ} (hH : 0<H)
    (hf : ∀ n≤H,b*((labels n).card:ℝ)-12*((n:ℝ)+1)≤4*number f n) :
    b*W H-12*(2+level H)≤4*mass f H := by
  have one (n : ℕ) : number (fun _ => 1) n=((labels n).card:ℝ) := by simp [number]
  have sum : ∑ k∈range H,(b*cell (number (fun _ => 1)) k-12*(k:ℝ)⁻¹) ≤
      ∑ k∈range H,4*cell (number f) k := by
    apply sum_le_sum
    intro k hk
    by_cases z : k=0
    · subst k;simp [cell]
    have p : (0:ℝ)<k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
    have d : (0:ℝ)<k*((k:ℝ)+1) := by positivity
    have t := hf k (mem_range.mp hk).le
    unfold cell
    rw [one,←mul_div_assoc,←mul_div_assoc]
    have eq : 12*(k:ℝ)⁻¹=12*((k:ℝ)+1)/(k*((k:ℝ)+1)) := by field_simp
    rw [eq,←sub_div]
    exact div_le_div_of_nonneg_right t d.le
  rw [sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at sum
  have harm : ∑ k∈range H,(k:ℝ)⁻¹≤level H := by
    have h := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ H)) (fun (i:ℕ) _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) i))
    calc
      _ ≤ ∑ k∈range (H+1),(k:ℝ)⁻¹ := h
      _ = _ := by rw [sum_range_succ'];simp [level,harmonic]
  have pos : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have head : b*((labels H).card:ℝ)/H-24≤4*number f H/H := by
    have ht := hf H le_rfl
    have hp : (1:ℝ)≤H := by exact_mod_cast hH
    have z : b*((labels H).card:ℝ)-24*H≤4*number f H := by linarith only [ht,hp]
    have j := div_le_div_of_nonneg_right z pos.le
    rwa [sub_div,mul_div_cancel_right₀ _ pos.ne'] at j
  rw [W,abel,abel,one]
  simp only [mul_add,←mul_div_assoc]
  linarith only [head,sum,harm]

lemma universal {p H : ℕ} (hp : p.Prime) (hHp : H<p) (hH : 0<H) (neg : Bool) :
    W H-12*(2+level H)≤4*mass (indicator p neg) H := by
  simpa only [one_mul] using transfer (b:=1) (f:=indicator p neg) hH (fun n hn => by
    have t := ThetaHardyQuarterLabels.lower hp (hn.trans_lt hHp) neg
    have sub : chosen p n neg ⊆ (labels n).filter (fun z => polarity p z=signValue neg) :=
      fun z hz => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    rw [number_indicator]
    have b := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
    linarith only [b,t,Nat.cast_nonneg (α:=ℝ) n])

#print axioms transfer
#print axioms universal
end Arxiv.«2501.03234».ThetaHardySignedLabelWeight
