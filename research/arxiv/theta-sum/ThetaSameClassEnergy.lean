import ThetaGapFourierCoefficients
import ThetaPrimeGapSigns

/-! The mean centered product at additive gap zero equals the entire
multiplicative Fourier energy at the specified level. -/
namespace Arxiv.«2501.03234».ThetaSameClassEnergy
open Filter Finset Complex MeasureTheory ThetaAdditiveGapTable ThetaGapFourierCoefficients
open ThetaLevelCoefficients ThetaFiniteProjection ThetaVarianceExhaustion ThetaNaturalPrimeMeans
open ThetaPrimeLaw ThetaProfiniteUnits ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaConditionalRows
open ThetaAdditiveGapCounts ThetaAdditiveGapKernel
open scoped Topology
noncomputable section
variable {q : ℕ} [NeZero q]

theorem density_zero : ThetaAdditiveGapKernel.kernel (density (q:=q)) 0=1/(q.totient:ℝ) := by
  have hφ : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [zero,←units_sum (fun a : ZMod q => (density a)^2) (fun a ha => by
    have hn : ¬a.val.Coprime q := by simpa only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using ha
    simp [density,hn])]
  have h (u : (ZMod q)ˣ) : (u:ZMod q).val.Coprime q := by
    simpa only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using u.isUnit
  simp only [density,if_pos (h _),sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  field_simp

theorem exact_energy (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    ThetaAdditiveGapKernel.kernel (table hAP F : ZMod q → ℝ) 0 /ThetaAdditiveGapKernel.kernel (density (q:=q)) 0=energy q := by
  classical
  let u := table hAP F (q:=q)
  let g (n : ℕ) := (q.totient:ℝ)*u n
  have hg : OnMod q g := fun n => by simp [g,ZMod.natCast_mod]
  have hφ : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hφ' : (q.totient:ℂ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have ht : transform q g=value := by
    funext χ
    rw [coefficients hAP hF χ,transform]
    simp only [g,ZMod.natCast_zmod_val,ofReal_mul,ofReal_natCast,mul_assoc,←mul_sum]
    field_simp
    rfl
  have H := model_square (transform q g) hAP
  have L : Tendsto (primeMean (fun p => (g p)^2)) atTop (𝓝 (energy q)) := by
    apply primeMean_of_close (g:=fun p => ‖model (transform q g) p‖^2) _ (by simpa only [ht,energy] using H)
    intro ε he
    filter_upwards [eventually_gt_atTop q] with p hp hprime
    have hc := hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (NeZero.pos q) h).not_gt hp)
    simpa only [inversion hg hc,norm_real,Real.norm_eq_abs,sq_abs,sub_self,abs_zero] using he
  have T := tendsto_nhds_unique (periodic_prime_mean hAP (q:=q) (f:=fun p => (g p)^2) (fun n => congrArg (·^2) (hg n))) L
  rw [←T,density_zero,div_div_eq_mul_div,div_one,zero]
  rw [←units_sum (fun a : ZMod q => (table hAP F a)^2) (fun a ha => by simp [inactive hAP F a ha])]
  simp only [unitMean,g,ZMod.natCast_zmod_val,mul_pow,←mul_sum,u]
  field_simp

#print axioms density_zero
#print axioms exact_energy
end
end Arxiv.«2501.03234».ThetaSameClassEnergy
