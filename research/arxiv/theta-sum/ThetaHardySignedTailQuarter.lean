import ThetaHardySignedTailAxis
import ThetaHardySignedTailMoving
import ThetaHardySignedTailCutoff
import ThetaHardySignedTailApproximation

/-! One quarter of the theta main term is carried by the predicted square-root tail. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailQuarter
open ThetaHardySignedTailApproximation ThetaHardyHeightScale ThetaHardyPrimeExceptionFilter
open ThetaHardyRowPrediction ThetaHardyFullCharge ThetaHardySignedTailMesh

theorem charge : Tendsto (fun p : ℕ => massCharge p (cap p 5)/log (p:ℝ)) primes (𝓝 (1/4)) := by
  have A := ThetaHardySignedTailAxis.original top (by norm_num : (0:ℝ)<5)
  have z := A.add ThetaHardySignedTailMoving.original
  rw [add_zero] at z
  exact z.congr fun p => by rw [mass_eq,add_div];rfl

theorem approximation : Tendsto (fun p : ℕ => (signedRows p (predicted p (cap p 5))-
    (p:ℝ)*massCharge p (cap p 5))/((p:ℝ)*log (p:ℝ))) primes (𝓝 0) := by
  have U := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp top))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ U
  filter_upwards [odd] with p pr
  let : Fact p.Prime := ⟨pr.1⟩
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.1.pos
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast pr.1.one_lt)
  obtain ⟨hp,sm,bd,_⟩ := ThetaHardySignedTailCutoff.scales pr.1
  have E := (ThetaHardySignedTailApproximation.original pr.2 hp sm).trans bd
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos pp lp)]
  apply (div_le_div_of_nonneg_right E (mul_pos pp lp).le).trans_eq
  change (p:ℝ)/((p:ℝ)*log (p:ℝ))=1/log (p:ℝ)
  field_simp

theorem original : Tendsto (fun p : ℕ => signedRows p (predicted p (cap p 5))/((p:ℝ)*log (p:ℝ))) primes (𝓝 (1/4)) := by
  have L := approximation.add charge
  rw [zero_add] at L
  apply L.congr'
  filter_upwards [odd] with p pr
  have pp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr pr.1.ne_zero
  field_simp
  <;> ring

end Arxiv.«2501.03234».ThetaHardySignedTailQuarter
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailQuarter.charge
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailQuarter.original
