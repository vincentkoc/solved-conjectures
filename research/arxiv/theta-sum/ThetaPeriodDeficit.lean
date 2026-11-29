import ThetaPeriodDeficitLower
import ThetaPeriodDeficitUpper
import ThetaProgressionProjection

/-! The least limiting squared error for the canonical prime theta residual at each fixed period. -/
namespace Arxiv.«2501.03234».ThetaPeriodDeficit
open Finset Filter Topology Complex ThetaNaturalPrimeMeans ThetaLevelCoefficients ThetaFiniteProjection
open ThetaProgressionProjection ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaDiagonalConstant
open ThetaVarianceExhaustion ThetaOddDivisorDeficit
noncomputable section

def error (g : ℕ → ℝ) (p : ℕ) := (((S p:ℝ)/p-Real.log p/2)-g p)^2

private theorem model_limit {V : ℝ} (hV : Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 V))
    (hAP : ProgressionMangoldt) {m : ℕ} [NeZero m] {g : ℕ → ℝ} (hg : OnMod m g) :
    ∃ L : ℝ,V-energy m≤L ∧ Tendsto (primeMean (error g)) atTop (𝓝 L) := by
  let f := fun n => g n-diagonalConstant
  have hf : OnMod m f := fun n => by dsimp [f];rw [hg n]
  let b := transform m f
  refine ⟨V-energy m+∑ χ,‖value χ-b χ‖^2,le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _),?_⟩
  apply primeMean_of_close _ (squared_error b hV hAP)
  intro e he
  filter_upwards [eventually_gt_atTop m] with p hp hprim
  have hc := hprim.coprime_iff_not_dvd.mpr (fun hd => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))
  simp only [b,inversion hf hc,←ofReal_sub,norm_real,Real.norm_eq_abs,sq_abs]
  have hz : (centered p-f p)^2=error g p := by change ((residual p-diagonalConstant)-(g p-diagonalConstant))^2=_;unfold error;change _=(residual p-g p)^2;ring
  rw [hz,sub_self,abs_zero];exact he

theorem original (hAP : ProgressionMangoldt) :
    ∃ c : ℝ,0<c ∧ ∀ m : ℕ,0 < m → ∃ E : ℝ,
      c*gap m≤E ∧ E≤898560*gap m ∧
      (∃ g : ℕ → ℝ,OnMod m g ∧ Tendsto (primeMean (error g)) atTop (𝓝 E)) ∧
      ∀ g : ℕ → ℝ,OnMod m g → ∃ L : ℝ,E≤L ∧ Tendsto (primeMean (error g)) atTop (𝓝 L) := by
  obtain ⟨c,hc,hlow⟩ := ThetaPeriodDeficitLower.original
  obtain ⟨_,V,_,_,_,_,hV,_⟩ := S_prime_class_statistics hAP
  refine ⟨c,hc,?_⟩
  intro m hm
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨V-energy m,hlow hV hAP m,ThetaPeriodDeficitUpper.original hV hAP m,?_,fun _ hg => model_limit hV hAP hg⟩
  let g := fun n => diagonalConstant+predictor m n
  have hg : OnMod m g := fun n => by dsimp [g];rw [predictor_periodic m n]
  refine ⟨g,hg,?_⟩
  apply (optimal_error m hV hAP).congr
  intro X;unfold primeMean;congr 1;apply sum_congr rfl;intro p _
  change (residual p-diagonalConstant-predictor m p)^2=(residual p-(diagonalConstant+predictor m p))^2
  ring

#print axioms original
end
end Arxiv.«2501.03234».ThetaPeriodDeficit
