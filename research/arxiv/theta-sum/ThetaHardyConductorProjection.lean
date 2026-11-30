import ThetaFullConductorTailConstant
import ThetaConductorTailCertificate

/-! The mean-square error of a finite theta model supported on characters of conductor at most the cutoff. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
namespace Arxiv.«2501.03234».ThetaHardyConductorProjection
open ThetaFullVarianceTail (through)
open ThetaSpectralVariance (Mode modesAt descend)
open ThetaFiniteProjection (model energy)
open ThetaLevelCoefficients (centered value)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)

local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos _).ne'⟩

abbrev Character (h : ℕ) := DirichletCharacter ℂ h.factorial

def modes (h : ℕ) : Finset (Character h) := univ.filter fun χ => χ.conductor≤h
def omitted (h : ℕ) : ℝ := (∑' u : Mode,u.mass)-∑ u∈through h,u.mass

lemma retained (h : ℕ) (hAP : ProgressionMangoldt) :
    (∑ χ∈modes h,‖value χ‖^2)=∑ u∈through h,u.mass := by
  classical
  have eq : (modes h).image descend=through h := by
    ext u
    simp only [through,modesAt,modes,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨χ,lo,rfl⟩
      exact ⟨⟨χ,rfl⟩,lo⟩
    · rintro ⟨⟨χ,rfl⟩,lo⟩
      exact ⟨χ,lo,rfl⟩
  rw [←eq,sum_image (fun _ _ _ _ e => ThetaSpectralVariance.descend_injective e)]
  exact sum_congr rfl (fun χ _ => (congrArg (fun x : ℂ => ‖x‖^2) (ThetaSpectralVariance.value_descend χ hAP)).symm)

lemma variance (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => (centered p)^2)) atTop (𝓝 (∑' u : Mode,u.mass)) := by
  obtain ⟨_,_,_,_,_,_,hV,_⟩ := ThetaCharacterPrimeMeans.S_prime_class_statistics hAP
  rwa [(ThetaSpectralVariance.parseval hV hAP).tsum_eq]

theorem pythagoras (h : ℕ) (b : Character h → ℂ) (zero : ∀ χ,h<χ.conductor → b χ=0)
    (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => ‖(centered p:ℂ)-model b p‖^2)) atTop
      (𝓝 (omitted h+∑ χ∈modes h,‖value χ-b χ‖^2)) := by
  classical
  have eq : (∑ χ∈(modes h)ᶜ,‖value χ-b χ‖^2)=∑ χ∈(modes h)ᶜ,‖value χ‖^2 := by
    apply sum_congr rfl
    intro χ x
    have hi : h<χ.conductor := by simpa [modes] using x
    rw [zero χ hi,sub_zero]
  have v := ThetaFiniteProjection.squared_error b (variance hAP) hAP
  have a := sum_add_sum_compl (modes h) (fun χ : Character h => ‖value χ‖^2)
  have d := sum_add_sum_compl (modes h) (fun χ : Character h => ‖value χ-b χ‖^2)
  rw [eq] at d
  unfold omitted
  rw [←retained h hAP]
  convert v using 2
  unfold energy
  linarith only [a,d]

end Arxiv.«2501.03234».ThetaHardyConductorProjection
#print axioms Arxiv.«2501.03234».ThetaHardyConductorProjection.pythagoras
