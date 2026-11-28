import ThetaAdditiveGapTable
import ThetaSpectralVariance

/-! The multiplicative Fourier coefficients of the centered prime-class density table. -/
namespace Arxiv.«2501.03234».ThetaGapFourierCoefficients
open Filter Finset Complex MeasureTheory ThetaAdditiveGapTable ThetaLevelCoefficients
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaDirichletRows
open scoped Topology
noncomputable section
variable {q : ℕ} [NeZero q]

theorem units_sum {A : Type*} [AddCommMonoid A] (f : ZMod q → A)
    (hf : ∀ a, ¬IsUnit a → f a=0) :
    ∑ u : (ZMod q)ˣ,f (u:ZMod q)=∑ a : ZMod q,f a := by
  classical
  calc
    _ = ∑ a∈univ.filter IsUnit,f a := by
      apply sum_bij (fun (u : (ZMod q)ˣ) _ => (u:ZMod q))
      · intro u _; exact mem_filter.mpr ⟨mem_univ _,u.isUnit⟩
      · intro u _ v _ he; exact Units.ext he
      · intro a ha; obtain ⟨u,rfl⟩ := (mem_filter.mp ha).2; exact ⟨u,mem_univ _,rfl⟩
      · intros; rfl
    _ = _ := by
      rw [sum_filter];apply sum_congr rfl;intro a _;split_ifs with h
      · rfl
      · exact (hf a h).symm

theorem inactive (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) (a : ZMod q) (ha : ¬IsUnit a) :
    table hAP F a=0 := by
  have hn : ¬a.val.Coprime q := by simpa only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using ha
  simp [table,hn]

theorem coefficients (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (χ : DirichletCharacter ℂ q) :
    value χ=∑ u : (ZMod q)ˣ,(table hAP F (u:ZMod q):ℂ)*χ (u:ZMod q) := by
  rw [units_sum (fun a : ZMod q => (table hAP F a:ℂ)*χ a) (fun a ha => by simp [inactive hAP F a ha])]
  have L := coefficient_limit χ hAP
  apply Complex.ext
  · have Lr := continuous_re.continuousAt.tendsto.comp L
    have H := weighted hAP hF (fun a : ZMod q => (χ a).re)
    simp only [re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    simp_rw [mul_comm (table hAP F _)]
    apply tendsto_nhds_unique _ H
    simpa only [Function.comp_def,meanC_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,symbol,
      ThetaPairBiasThree.center,ThetaLevelCoefficients.centered] using Lr
  · have Li := continuous_im.continuousAt.tendsto.comp L
    have H := weighted hAP hF (fun a : ZMod q => (χ a).im)
    simp only [im_sum,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    simp_rw [mul_comm (table hAP F _)]
    apply tendsto_nhds_unique _ H
    simpa only [Function.comp_def,meanC_im,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add,symbol,
      ThetaPairBiasThree.center,ThetaLevelCoefficients.centered] using Li

#print axioms coefficients
end
end Arxiv.«2501.03234».ThetaGapFourierCoefficients
