import ThetaHardyDoubleLogCutoff
import ThetaHardySignedTailApproximation

/-! Deterministic separation of the extreme rows at the moving cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseSeparation
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardyExtremeCutoff (eligible extreme)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaHardyFullCharge (massCharge)

lemma powers (m : ℕ) : Tendsto (fun p : ℕ => ((height p:ℝ)+1)^m/p) atTop (𝓝 0) := by
  have e := (tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ)<4)).const_mul ((6:ℝ)^m)
  rw [mul_zero] at e
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ (e.comp ThetaHardyRelativeCutoffCount.index_grows)
  filter_upwards [eventually_gt_atTop 0,ThetaHardyRelativeCutoffCount.index_grows.eventually_ge_atTop 1] with p pos big
  let k := Nat.log 4 p
  change 1≤k at big
  have lo : 4^k≤p := Nat.pow_log_le_self 4 pos.ne'
  have hi : p≤4^(k+1) := (Nat.lt_pow_succ_log_self (by decide) p).le
  have bound := ThetaHardyDoubleLogCutoff.small hi
  have heightSize : (height p:ℝ)+1≤6*(k:ℝ) := by exact_mod_cast (show height p+1≤6*k by omega)
  change _≤6^m*((k:ℝ)^m/(4:ℝ)^k)
  rw [←mul_div_assoc,←mul_pow]
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) heightSize m) (by positivity)
    (by exact_mod_cast lo)

theorem admissible : ∀ᶠ p : ℕ in atTop,eligible p (height p) ∧ height p<p ∧ 2*(height p)^2<p := by
  filter_upwards [(powers 4).eventually_lt_const (by norm_num : (0:ℝ)<1/300),eventually_gt_atTop 0] with p small positive
  let H := height p
  have hpos : 0<H := Nat.succ_pos _
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr positive
  rw [div_lt_iff₀ pos] at small
  have room : 300*(H+1)^4<p := by
    change ((H:ℝ)+1)^4 < _ at small
    exact_mod_cast (by linarith only [small] : 300*((H:ℝ)+1)^4<p)
  let D := (H+1)*(2*H+1)
  have threshold : (8*D+H+1)^2≤300*(H+1)^4 := by
    have b : 8*D+H+1≤17*(H+1)^2 := by dsimp only [D];ring_nf;omega
    calc _ ≤ (17*(H+1)^2)^2 := Nat.pow_le_pow_left b _
         _ = 289*(H+1)^4 := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (by decide : 289≤300)
  have hN : 8*D+H+1≤p.sqrt := Nat.le_sqrt.mpr (by simpa only [←sq] using threshold.trans room.le)
  have hp1 : H≤300*(H+1)^4 := by ring_nf;omega
  have hp2 : 2*H^2≤300*(H+1)^4 := by ring_nf;omega
  refine ⟨⟨hpos,by omega,?_⟩,hp1.trans_lt room,hp2.trans_lt room⟩
  change (4*p.sqrt+2)*D<p
  have hm := Nat.mul_le_mul_right p.sqrt (show 8*D+1≤p.sqrt by omega)
  nlinarith only [hm,Nat.sqrt_le p,hN,Nat.zero_le (H*p.sqrt)]

theorem approximation : ∀ᶠ p : ℕ in atTop,p.Prime →
    |signedRows p (extreme p (height p))/(p:ℝ)-massCharge p (height p)|≤6*((height p:ℝ)+1)^2/p := by
  filter_upwards [admissible,eventually_gt_atTop 2] with p ⟨elig,lt,size⟩ big hp
  let : Fact p.Prime := ⟨hp⟩
  have odd : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  have u := ThetaHardySignedTailApproximation.original odd lt size
  rw [ThetaHardyExtremeCutoff.exact_set odd elig,←ThetaHardyRowPrediction.predicted_prime]
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr (by omega)
  rw [show signedRows p _/(p:ℝ)-massCharge p (height p)=(signedRows p (ThetaHardyRowPrediction.predicted p (height p))-(p:ℝ)*massCharge p (height p))/p by field_simp,abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  exact u.trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) (height p)])

end Arxiv.«2501.03234».ThetaHardySparseSeparation
#print axioms Arxiv.«2501.03234».ThetaHardySparseSeparation.admissible
#print axioms Arxiv.«2501.03234».ThetaHardySparseSeparation.approximation
