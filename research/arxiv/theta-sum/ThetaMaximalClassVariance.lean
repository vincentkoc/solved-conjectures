import ThetaLinearClassVariance
import ThetaPrimeClassDistanceScale

/-! The best normalized Lipschitz test separates prime residue classes at exact quadratic order. -/
namespace Arxiv.«2501.03234».ThetaMaximalClassVariance
open Finset Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass ThetaNonlinearClassVariance
open ThetaPrimeLawFibres ThetaShortConditionalLaw ThetaPrimeConductorProduct
noncomputable section

def variance (hAP : ProgressionMangoldt) (q : ℕ) [NeZero q] (F : G →₁[haar] ℝ) (φ : ℝ → ℝ) : ℝ :=
  ThetaPrimeLawFibres.average q (fun u =>
    ((∫ x,φ x ∂(law F (positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u))))-
      (∫ x,φ x ∂(haarLaw F)))^2)

theorem agrees (hAP : ProgressionMangoldt) (q : ℕ) [NeZero q] (F : G →₁[haar] ℝ)
    {φ : ℝ → ℝ} (h : Continuous φ) : variance hAP q F φ=spread q F φ := by
  unfold variance spread bias
  have E : (∫ x,φ x ∂(haarLaw F))=∫ x,φ (F x) ∂haar :=
    integral_map (Lp.aestronglyMeasurable F).aemeasurable h.aestronglyMeasurable
  simp_rw [ThetaPrimeLawFibres.law q hAP F _ h,E]

def best (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) (q : ℕ) : ℝ :=
  if h : q=0 then 0 else
    let _ : NeZero q := ⟨h⟩
    sSup {x : ℝ | ∃ φ : ℝ → ℝ,LipschitzWith 1 φ ∧ x=variance hAP q F φ}

theorem sandwich (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} (hq : q.Prime) (ho : _root_.Odd q) :
    ThetaAllConductorEnergy.energy q ≤ best hAP F q ∧ best hAP F q ≤ multipleMass q := by
  let inst : NeZero q := ⟨hq.ne_zero⟩
  let s := {x : ℝ | ∃ φ : ℝ → ℝ,LipschitzWith 1 φ ∧ x=variance hAP q F φ}
  have upper : ∀ x∈s,x ≤ multipleMass q := by
    rintro _ ⟨φ,hp,rfl⟩
    rw [agrees hAP q F hp.continuous];exact ThetaNonlinearClassVariance.original hAP hF hq hp
  have lower : ThetaAllConductorEnergy.energy q∈s := ⟨id,LipschitzWith.id,
    ((agrees hAP q F continuous_id).trans (ThetaLinearClassVariance.prime hAP hF hq ho)).symm⟩
  simp only [best,dif_neg hq.ne_zero]
  exact ⟨le_csSup (show BddAbove s from ⟨_,upper⟩) lower,csSup_le ⟨_,lower⟩ upper⟩

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ q : ℕ in primes,
      constant-ε < (q:ℝ)^2*best hAP F q ∧ (q:ℝ)^2*best hAP F q < constantSum+ε := by
  have lo := ThetaPrimeConductorProduct.original.eventually_const_lt (show constant-ε<constant by linarith)
  have hi := ThetaPrimeDivisibleMass.original.eventually_lt_const (show constantSum<constantSum+ε by linarith)
  rw [primes,eventually_inf_principal] at lo hi ⊢
  filter_upwards [lo,hi,eventually_gt_atTop 2] with q l h g pr
  obtain ⟨a,b⟩ := sandwich hAP hF pr (pr.odd_of_ne_two g.ne')
  exact ⟨(l pr).trans_le (mul_le_mul_of_nonneg_left a (sq_nonneg _)),
    (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_lt (h pr)⟩

#print axioms agrees
#print axioms sandwich
#print axioms original
end
end Arxiv.«2501.03234».ThetaMaximalClassVariance
