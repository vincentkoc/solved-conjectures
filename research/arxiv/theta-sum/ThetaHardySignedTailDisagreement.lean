import ThetaHardySignedTailApproximation
import ThetaHardySignedTailCutoff
import ThetaHardyAllHeightPrediction

/-! Quantitative transfer from primitive labels to the signed subtotal on actual high rows. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailDisagreement
open ThetaHardySignedTailApproximation ThetaHardySignedTailCutoff ThetaHardyThresholdSandwich
open ThetaHardyRowPrediction ThetaHardyHeightScale

lemma compare (p : ℕ) (A B : Finset ℕ) (C : ℝ)
    (small : ∀ h,h∈A \ B ∨ h∈B \ A → |(S' h p:ℝ)|≤C) :
    |signedRows p A-signedRows p B|≤(disagreement A B:ℝ)*C := by
  classical
  let f h := (S' h p:ℝ)
  have e (J : Finset ℕ) (mem : ∀ h∈J,h∈A \ B ∨ h∈B \ A) : |∑ h∈J,f h|≤(J.card:ℝ)*C := by
    apply (abs_sum_le_sum_abs ..).trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (fun h mh => small h (mem h mh))
  have left := e (A \ B) (fun _ h => Or.inl h)
  have right := e (B \ A) (fun _ h => Or.inr h)
  have dec (U V : Finset ℕ) : U \ (U∩V)=U \ V := by ext; simp
  have a := sum_sdiff (f:=f) (show A∩B⊆A from inter_subset_left)
  have b := sum_sdiff (f:=f) (show B∩A⊆B from inter_subset_left)
  rw [dec] at a b
  rw [inter_comm B A] at b
  change |(∑ h∈A,f h)-(∑ h∈B,f h)|≤_
  rw [←a,←b,add_sub_add_right_eq_sub]
  apply (abs_sub ..).trans
  simpa only [disagreement,Nat.cast_add,add_mul] using add_le_add left right

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) :
    Tendsto (fun i => (signedRows (p i) (above (p i) (5*√(p i:ℝ)))-
      signedRows (p i) (predicted (p i) (cap (p i) 5)))/((p i:ℝ)*log (p i:ℝ))) l (𝓝 0) := by
  let A i := above (p i) (5*√(p i:ℝ))
  let B i := predicted (p i) (cap (p i) 5)
  have L := (ThetaHardyAllHeightPrediction.original pr P (by norm_num : (0:ℝ)<5)).mul_const 11
  rw [zero_mul] at L
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ L
  filter_upwards [pr] with i pi
  let : Fact (p i).Prime := ⟨pi.1⟩
  have pp : (0:ℝ)<p i := Nat.cast_pos.mpr pi.1.pos
  have lp : 0<log (p i:ℝ) := log_pos (by exact_mod_cast pi.1.one_lt)
  have rt := sqrt_pos.mpr pp
  have bd := compare (p i) (A i) (B i) _ (mistakes pi.2)
  change |(signedRows (p i) (A i)-signedRows (p i) (B i))/((p i:ℝ)*log (p i:ℝ))|≤
    (disagreement (A i) (B i):ℝ)/(√(p i:ℝ)*log (p i:ℝ))*11
  rw [abs_div,abs_of_pos (mul_pos pp lp)]
  apply (div_le_div_of_nonneg_right bd (mul_pos pp lp).le).trans_eq
  field_simp [rt.ne',lp.ne',pp.ne']
  nlinarith only [Real.sq_sqrt pp.le]

end Arxiv.«2501.03234».ThetaHardySignedTailDisagreement
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailDisagreement.original
