import ThetaFixedOrderFourierLoss

/-! Any lcm-visible mode absent from all fixed-order tables lies above the larger conductor cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderCapturedConductors
open ThetaFixedOrderResidueTables (level)
open ThetaFixedOrderConductorPacking (fits)
open ThetaPairwiseFourierLoss (Character)
open ThetaFixedOrderFourierLoss (hidden extra floorRisk)
open ThetaHardyConductorProjection (omitted)
open ThetaFullVarianceTail (through mem_through)
open ThetaSpectralVariance (Mode descend)
open ThetaDisjointPrimeCofactors (missing)
open ThetaLevelCoefficients (value)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def cutoff (r h : ℕ) := h.sqrt^(r+1)

theorem covered {r h q : ℕ} (rp : 0<r) (pos : 0<h) (dvd : q∣level h) (small : q≤cutoff r h) : fits r h q := by
  apply ThetaFixedOrderConductorPacking.original rp pos dvd
  calc q^2 ≤ (h.sqrt^(r+1))^2 := Nat.pow_le_pow_left small _
       _ = (h.sqrt^2)^(r+1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
       _ ≤ h^(r+1) := Nat.pow_le_pow_left (by simpa only [sq] using Nat.sqrt_le h) _

theorem bounded {r h : ℕ} (rp : 0<r) (pos : 0<h) (hAP : ProgressionMangoldt) :
    0≤extra r h ∧ extra r h≤omitted (cutoff r h) := by
  classical
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  let U := (hidden r h).image descend
  have eq : extra r h=∑ u∈U,u.mass := by
    rw [show (∑ u∈U,u.mass)=∑ χ∈hidden r h,(descend χ).mass from
      sum_image (fun _ _ _ _ e => ThetaSpectralVariance.descend_injective e)]
    apply sum_congr rfl
    intro χ _
    exact (congrArg (fun z : ℂ => ‖z‖^2) (ThetaSpectralVariance.value_descend χ hAP)).symm
  have disjoint : Disjoint U (through (cutoff r h)) := by
    rw [disjoint_left]
    intro u hu small
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hu
    have miss : ¬fits r h χ.conductor := (mem_filter.mp hχ).2
    exact miss (covered rp pos χ.conductor_dvd_level ((mem_through _ _).mp small))
  have mass := (ThetaSpectralVariance.original_variance hAP).1.sum_le_tsum (U ∪ through (cutoff r h)) (fun u _ => sq_nonneg _)
  rw [sum_union disjoint] at mass
  rw [eq]
  exact le_sub_iff_add_le.mpr mass

theorem sandwich {r h : ℕ} (rp : 0<r) (pos : 0<h) (hAP : ProgressionMangoldt) :
    missing (level h)≤floorRisk r h ∧ floorRisk r h≤ missing (level h)+omitted (cutoff r h) :=
  ⟨le_add_of_nonneg_right (bounded rp pos hAP).1,add_le_add_right (bounded rp pos hAP).2 _⟩

end Arxiv.«2501.03234».ThetaFixedOrderCapturedConductors
#print axioms Arxiv.«2501.03234».ThetaFixedOrderCapturedConductors.covered
#print axioms Arxiv.«2501.03234».ThetaFixedOrderCapturedConductors.sandwich
