import ThetaFixedOrderPrimeProducts
import ThetaFixedOrderConductorMass

/-! A finite lower bound on the loss from restricting all residue interactions to a fixed order. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaFixedOrderGapWindow
open ThetaDyadicTripleConductors (band)
open ThetaFixedOrderPrimeProducts (family)
open ThetaFixedOrderFourierLoss (extra)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaAllConductorEnergy (energy)

theorem finite (hAP : ProgressionMangoldt) : ∃ c : ℝ,0<c ∧ ∀ {r H x : ℕ},H.sqrt≤x → 2*x≤H → 2≤x →
    (((band 1 x).card.choose (r+1):ℕ):ℝ)*c/((2*(x:ℝ))^(r+1))^2≤extra r H := by
  obtain ⟨c,_,pos,_,charges⟩ := ThetaAllConductorEnergy.original
  refine ⟨c,pos,?_⟩
  intro r H x lo hi start
  have prop := fun q (hq : q∈family (r+1) x) => ThetaFixedOrderPrimeProducts.properties lo hi start hq
  have total := ThetaFixedOrderConductorMass.lower hAP (family (r+1) x) (fun q hq =>
    ⟨(prop q hq).1,(prop q hq).2.1,(prop q hq).2.2.1,(prop q hq).2.2.2.1⟩)
  have term (q : ℕ) (hq : q∈family (r+1) x) : c/((2*(x:ℝ))^(r+1))^2≤energy q := by
    obtain ⟨ho,hq',_,_,max⟩ := prop q hq
    have qp : 0<(q:ℝ) := Nat.cast_pos.mpr ho.pos
    have max' : (q:ℝ)≤(2*(x:ℝ))^(r+1) := by exact_mod_cast max
    exact (div_le_div_of_nonneg_left pos.le (sq_pos_of_pos qp) (pow_le_pow_left₀ qp.le max' 2)).trans (charges q ho hq').1
  simpa only [sum_const,nsmul_eq_mul,ThetaFixedOrderPrimeProducts.count,mul_div_assoc] using (sum_le_sum term).trans total

end Arxiv.«2501.03234».ThetaFixedOrderGapWindow
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapWindow.finite
