import ThetaFixedOrderFourierLoss
import ThetaHiddenConductorMass

/-! The extra error over the full lcm contains the energy of every finite set of uncaptured odd conductors dividing that lcm. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaFixedOrderConductorMass
open ThetaFixedOrderResidueTables (level)
open ThetaFixedOrderConductorPacking (fits)
open ThetaFixedOrderFourierLoss (hidden extra)
open ThetaSpectralVariance (Mode descend modesAt)
open ThetaLevelCoefficients (value)
open ThetaConductorFibers (block)
open ThetaAllConductorEnergy (energy)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

theorem lower {r h : ℕ} (hAP : ProgressionMangoldt) (s : Finset ℕ)
    (hm : ∀ q∈s,Odd q ∧ 1<q ∧ q∣level h ∧ ¬fits r h q) :
    ∑ q∈s,energy q≤extra r h := by
  classical
  let U := (hidden r h).image descend
  have eq : extra r h=∑ u∈U,u.mass := by
    rw [show (∑ u∈U,u.mass)=∑ χ∈hidden r h,(descend χ).mass from
      sum_image (fun _ _ _ _ e => ThetaSpectralVariance.descend_injective e)]
    apply sum_congr rfl
    intro χ _
    exact (congrArg (fun z : ℂ => ‖z‖^2) (ThetaSpectralVariance.value_descend χ hAP)).symm
  have disjoint : ∀ q∈s,∀ r∈s,q≠r → Disjoint (block q) (block r) := by
    intro q _ r _ diff
    exact disjoint_left.mpr (fun _ e f => diff ((ThetaConductorFibers.modulus e).symm.trans (ThetaConductorFibers.modulus f)))
  have sub : s.biUnion block⊆U := by
    intro u hu
    obtain ⟨q,m,e⟩ := mem_biUnion.mp hu
    have property := hm q m
    have same := ThetaConductorFibers.modulus e
    have visible : u∈modesAt (level h) := (ThetaSpectralVariance.mem_modesAt u).mpr (same ▸ property.2.2.1)
    obtain ⟨χ,_,rfl⟩ := mem_image.mp visible
    apply mem_image.mpr ⟨χ,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change (descend χ).modulus=q at same
    exact fun cap => property.2.2.2 (same ▸ cap)
  rw [eq]
  calc ∑ q∈s,energy q=∑ q∈s,∑ u∈block q,u.mass := by
         apply sum_congr rfl
         intro q m
         exact (show ThetaConductorFibers.mass q=energy q by
           rw [ThetaConductorFibers.measure,if_pos ⟨(hm q m).1,(hm q m).2.1⟩]).symm
       _=∑ u∈s.biUnion block,u.mass := (sum_biUnion disjoint).symm
       _≤_ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

end Arxiv.«2501.03234».ThetaFixedOrderConductorMass
#print axioms Arxiv.«2501.03234».ThetaFixedOrderConductorMass.lower
