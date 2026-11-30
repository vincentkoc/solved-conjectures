import ThetaPairwiseConductorSplit
import ThetaPairwiseFourierLoss

/-! Any lcm-visible mode absent from all pairs lies above the larger conductor cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairwiseCapturedConductors
open ThetaPairwiseResidueTables (level covers)
open ThetaPairwiseFourierLoss (Character hidden extra floorRisk)
open ThetaHardyConductorProjection (omitted)
open ThetaFullVarianceTail (through mem_through)
open ThetaSpectralVariance (Mode descend)
open ThetaDisjointPrimeCofactors (missing)
open ThetaLevelCoefficients (value)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

theorem covered {h q : ℕ} (pos : 0<h) (dvd : q∣level h) (small : q≤h*h.sqrt) : covers h q := by
  obtain ⟨a,ha,b,hb,co,eq⟩ := ThetaPairwiseConductorSplit.split pos dvd small
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,by change q∣Nat.lcm a b;rw [co.lcm_eq_mul,eq]⟩

theorem bounded {h : ℕ} (pos : 0<h) (hAP : ProgressionMangoldt) :
    0≤extra h ∧ extra h≤omitted (h*h.sqrt) := by
  classical
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  let U := (hidden h).image descend
  have eq : extra h=∑ u∈U,u.mass := by
    rw [show (∑ u∈U,u.mass)=∑ χ∈hidden h,(descend χ).mass from
      sum_image (fun _ _ _ _ e => ThetaSpectralVariance.descend_injective e)]
    apply sum_congr rfl
    intro χ _
    exact (congrArg (fun z : ℂ => ‖z‖^2) (ThetaSpectralVariance.value_descend χ hAP)).symm
  have disjoint : Disjoint U (through (h*h.sqrt)) := by
    rw [disjoint_left]
    intro u hu small
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hu
    have miss : ¬covers h χ.conductor := (mem_filter.mp hχ).2
    exact miss (covered pos χ.conductor_dvd_level ((mem_through _ _).mp small))
  have mass := (ThetaSpectralVariance.original_variance hAP).1.sum_le_tsum (U ∪ through (h*h.sqrt)) (fun u _ => sq_nonneg _)
  rw [sum_union disjoint] at mass
  rw [eq]
  exact le_sub_iff_add_le.mpr mass

theorem sandwich {h : ℕ} (pos : 0<h) (hAP : ProgressionMangoldt) :
    missing (level h)≤floorRisk h ∧ floorRisk h≤ missing (level h)+omitted (h*h.sqrt) :=
  ⟨le_add_of_nonneg_right (bounded pos hAP).1,add_le_add_right (bounded pos hAP).2 _⟩

end Arxiv.«2501.03234».ThetaPairwiseCapturedConductors
#print axioms Arxiv.«2501.03234».ThetaPairwiseCapturedConductors.covered
#print axioms Arxiv.«2501.03234».ThetaPairwiseCapturedConductors.sandwich
