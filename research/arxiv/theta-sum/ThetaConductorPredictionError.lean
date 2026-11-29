import ThetaDisjointPrimeCofactors
import ThetaProgressionProjection
import ThetaFullVarianceTail
import ThetaConductorFibers

/-! The exact limiting prediction error of the original prime residual at any fixed period. -/
namespace Arxiv.«2501.03234».ThetaConductorPredictionError
open Finset Filter Topology Complex ThetaNaturalPrimeMeans ThetaLevelCoefficients ThetaFiniteProjection
open ThetaProgressionProjection ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaDiagonalConstant
open ThetaVarianceExhaustion ThetaDisjointPrimeCofactors ThetaSpectralVariance ThetaConductorFibers
noncomputable section

theorem exact {V : ℝ} (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V))
    (hAP : ProgressionMangoldt) (m : ℕ) [NeZero m] : missing m=V-energy m := by
  have G := ((ThetaFullVarianceTail.missing_mass hV hAP m).tsum_fiberwise Mode.modulus).tsum_eq
  rw [missing,←G]
  apply tsum_congr;intro q
  change lost m q=∑' u : Mode.modulus ⁻¹' ({q}:Set ℕ),if u.val.modulus∣m then 0 else u.val.mass
  have eq (u : Mode.modulus ⁻¹' ({q}:Set ℕ)) : u.val.modulus=q := u.prop
  by_cases d : q∣m
  · simp [eq,lost,d]
  · simp only [eq,lost,if_neg d,fiber,ThetaConductorFibers.measure]
    by_cases ho : _root_.Odd q
    · have ne : q≠1 := by rintro rfl;exact d (one_dvd _)
      have qpos := ho.pos
      simp [ho,show 1 < q by omega]
    · simp [ho,ThetaConductorPowerLimits.even_zero ho]

def error (g : ℕ → ℝ) (p : ℕ) := (((S p:ℝ)/p-Real.log p/2)-g p)^2

theorem projection (hAP : ProgressionMangoldt) (m : ℕ) (hm : 0 < m) :
    (∃ g : ℕ → ℝ,OnMod m g ∧ Tendsto (primeMean (error g)) atTop (𝓝 (missing m))) ∧
    ∀ g : ℕ → ℝ, OnMod m g → ∃ L : ℝ, missing m ≤ L ∧ Tendsto (primeMean (error g)) atTop (𝓝 L) := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨_,V,_,_,_,_,hV,_⟩ := S_prime_class_statistics hAP
  rw [exact hV hAP m]
  constructor
  · let g := fun n => diagonalConstant+predictor m n
    refine ⟨g,fun n => by dsimp [g];rw [predictor_periodic m n],?_⟩
    apply (optimal_error m hV hAP).congr
    intro X;unfold primeMean;congr 1;apply sum_congr rfl;intro p _
    change (residual p-diagonalConstant-predictor m p)^2=(residual p-(diagonalConstant+predictor m p))^2
    ring
  · intro g hg
    let f := fun n => g n-diagonalConstant
    have hf : OnMod m f := fun n => by dsimp [f];rw [hg n]
    let b := transform m f
    refine ⟨V-energy m+∑ χ,‖value χ-b χ‖^2,le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _),?_⟩
    apply primeMean_of_close _ (squared_error b hV hAP)
    intro e he
    filter_upwards [eventually_gt_atTop m] with p hp hprim
    have hc := hprim.coprime_iff_not_dvd.mpr (fun hd => hp.not_ge (Nat.le_of_dvd hm hd))
    simp only [b,inversion hf hc,←ofReal_sub,norm_real,Real.norm_eq_abs,sq_abs]
    have hz : (centered p-f p)^2=error g p := by change ((residual p-diagonalConstant)-(g p-diagonalConstant))^2=(residual p-g p)^2;ring
    rw [hz,sub_self,abs_zero];exact he

#print axioms exact
#print axioms projection
end
end Arxiv.«2501.03234».ThetaConductorPredictionError
