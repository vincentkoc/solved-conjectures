import Erdos478EntropyFromWeightedBoxes

/-! # Averaging over finite side information, including randomized observations -/
namespace Erdos478.WeightedInformation
open Real
noncomputable section
variable {X Y Z : Type*} [DecidableEq Y]

/-- The tangent majorant gives the average log correction in terms of conditional entropy alone. -/
theorem log_correction (Q : Law Z) (d : Z → ℝ) (pos : ∀ z∈Q.support,0≤d z) :
    Q.mean (fun z => log (2+d z))≤log (2+Q.mean d) := by
  have hd : 0≤Q.mean d := Finset.sum_nonneg fun z hz => mul_nonneg (Q.positive z hz).le (pos z hz)
  let b := 2+Q.mean d
  have hb : 0<b := by dsimp [b];linarith
  have per (z : Z) (hz : z∈Q.support) :
      log (2+d z)≤log b + b⁻¹*(d z-Q.mean d) := by
    have ha : 0<2+d z := by linarith only [pos z hz]
    have l := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at l
    have e : (2+d z)/b-1=b⁻¹*(d z-Q.mean d) := by field_simp;dsimp [b];ring
    linarith only [l,e]
  have v := Q.mean_mono per
  simp only [Law.mean_add,Law.mean_smul,Law.mean_sub,Law.mean_const,sub_self,mul_zero,add_zero] at v
  exact v

/-- Conditional laws of a finite experiment indexed by the observed side information. -/
theorem information_conditioned (Q : Law Z) (P : Z → Law X) (f g h : X → Y)
    (box : ∀ z∈Q.support,(P z).BoxBound f g h) :
    6*Q.mean (fun z => (P z).sourceEntropy)≤
      3*Q.mean (fun z => (P z).entropy f)+4*Q.mean (fun z => (P z).entropy g)+
      4*Q.mean (fun z => (P z).entropy h)+log 1331+29+
      18*log (2+Q.mean (fun z => (P z).sourceEntropy)) := by
  have v := Q.mean_mono (fun z hz => (P z).information_from_boxes f g h (box z hz))
  simp only [Law.mean_add,Law.mean_smul,Law.mean_const] at v
  linarith only [v,log_correction Q (fun z => (P z).sourceEntropy) (fun z _ => (P z).source_nonneg)]

#print axioms information_conditioned
end
end Erdos478.WeightedInformation
