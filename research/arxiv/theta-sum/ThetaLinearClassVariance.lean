import ThetaNonlinearClassVariance
import ThetaConductorPredictionError

/-! The identity test sees exactly the prime-conductor layer in the variance between classes. -/
namespace Arxiv.«2501.03234».ThetaLinearClassVariance
open Finset Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeLawFibres ThetaNonlinearClassVariance ThetaDiagonalConstant
open ThetaProgressionProjection ThetaLevelCoefficients ThetaPeriodMeans ThetaConditionalRows ThetaSpectralVariance
noncomputable section

theorem predictor_bias (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (q : ℕ) [NeZero q] (u : (ZMod q)ˣ) : bias q F id u=predictor q (u:ZMod q).val := by
  let r := (u:ZMod q).val
  have hq := NeZero.pos q
  have hr := ZMod.val_lt (u:ZMod q)
  have hu := ZMod.val_coe_unit_coprime u
  have H := ThetaClassResidualLaws.ordinary_tests hAP hq hr hu hF (φ:=id) continuous_id (K:=1) 1 (by
    intro x;simp only [id_eq,pow_one,one_mul];linarith)
  have R := original_mean q r hu hr hAP
  have T := tendsto_nhds_unique H R
  have E := tendsto_nhds_unique (prime_mean_lipschitz hAP hF LipschitzWith.id) (S_second_order_prime_mean hAP)
  unfold bias
  rw [ThetaPrimeLawFibres.law q hAP F u continuous_id,T,E];ring

theorem period (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (q : ℕ) [NeZero q] : spread q F id=ThetaFiniteProjection.energy q := by
  have R := periodic_prime_mean hAP (q:=q) (f:=fun n => (predictor q n)^2) (fun n => congrArg (·^2) (predictor_periodic q n))
  have H := ThetaFiniteProjection.model_square (ThetaLevelCoefficients.value (m:=q)) hAP
  have E : Tendsto (primeMean (fun n => (predictor q n)^2)) atTop (𝓝 (ThetaFiniteProjection.energy q)) := by
    apply H.congr;intro X;unfold primeMean;congr 1;apply sum_congr rfl;intro n _
    change ‖ThetaFiniteProjection.model (value (m:=q)) n‖^2=(predictor q n)^2
    rw [←predictor_real q n hAP,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have eq := tendsto_nhds_unique R E
  unfold spread ThetaPrimeLawFibres.average
  simp_rw [predictor_bias hAP hF]
  exact eq

theorem prime (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} [NeZero q] (hq : q.Prime) (ho : _root_.Odd q) :
    spread q F id=ThetaAllConductorEnergy.energy q := by
  classical
  have e := ThetaConductorFibers.measure q
  rw [if_pos (show _root_.Odd q ∧ 1<q from ⟨ho,hq.one_lt⟩)] at e
  rw [period hAP hF,←sum_modes q hAP,←e]
  symm
  apply sum_subset
  · intro u hu;rw [mem_modesAt,ThetaConductorFibers.modulus hu]
  · intro u hu hn
    by_contra nz
    have hd := (Nat.dvd_prime hq).mp ((mem_modesAt (m:=q) u).mp hu)
    have hb := ThetaConductorFibers.contains u nz
    obtain e|e := hd
    · rw [e] at hb;simp [ThetaConductorFibers.block] at hb
    · exact hn (e ▸ hb)

#print axioms predictor_bias
#print axioms period
#print axioms prime
end
end Arxiv.«2501.03234».ThetaLinearClassVariance
