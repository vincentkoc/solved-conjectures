import ThetaDyadicTripleConductors
import ThetaFixedMultiplePrimeCounts
import ThetaHiddenConductorMass

/-! A finite lower bound on the pairwise prediction gap from three exact prime-counting intervals. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaThreePrimeGapWindow
open ThetaDyadicTripleConductors (band conductors)
open ThetaPairwiseFourierLoss (extra)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaAllConductorEnergy (energy)

lemma count_limit (hAP : ProgressionMangoldt) {k : ℕ} (hk : 0<k) :
    Tendsto (fun x : ℕ => ((band k x).card:ℝ)*log x/x) atTop (𝓝 (k:ℝ)) := by
  have L := (ThetaFixedMultiplePrimeCounts.original hAP (k:=2*k) (by omega)).sub
    (ThetaFixedMultiplePrimeCounts.original hAP hk)
  have id : ((2*k:ℕ):ℝ)-(k:ℝ)=k := by push_cast;ring
  rw [id] at L
  apply L.congr
  intro x
  have sub : Nat.primesLE (k*x)⊆Nat.primesLE (2*k*x) := Nat.primesLE_mono (Nat.mul_le_mul_right x (by omega))
  simp only [band,card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,Nat.cast_sub (by
    simpa only [←Nat.primesLE_card_eq_primeCounting] using card_le_card sub : (k*x).primeCounting≤(2*k*x).primeCounting),sub_mul,sub_div]

theorem finite (hAP : ProgressionMangoldt) : ∃ c : ℝ,0<c ∧ ∀ {H x : ℕ},H.sqrt≤x → 8*x≤H → 2≤x →
    ((band 1 x).card:ℝ)*(band 2 x).card*(band 4 x).card*c/(64*(x:ℝ)^3)^2≤extra H := by
  obtain ⟨c,_,pos,_,charges⟩ := ThetaAllConductorEnergy.original
  refine ⟨c,pos,?_⟩
  intro H x lo hi start
  have prop := fun q (hq : q∈conductors x) => ThetaDyadicTripleConductors.properties lo hi start hq
  have total := ThetaHiddenConductorMass.lower hAP (conductors x) (fun q hq =>
    ⟨(prop q hq).1,(prop q hq).2.1,(prop q hq).2.2.1,(prop q hq).2.2.2.1⟩)
  have term (q : ℕ) (hq : q∈conductors x) : c/(64*(x:ℝ)^3)^2≤energy q := by
    obtain ⟨ho,hq',_,_,max⟩ := prop q hq
    have qp : 0<(q:ℝ) := Nat.cast_pos.mpr ho.pos
    have max' : (q:ℝ)≤64*(x:ℝ)^3 := by exact_mod_cast max
    exact (div_le_div_of_nonneg_left pos.le (sq_pos_of_pos qp) (pow_le_pow_left₀ qp.le max' 2)).trans (charges q ho hq').1
  have lower := (sum_le_sum term).trans total
  simp only [sum_const,nsmul_eq_mul,ThetaDyadicTripleConductors.count,Nat.cast_mul] at lower
  calc _=(((band 1 x).card:ℝ)*((band 2 x).card*(band 4 x).card))*(c/(64*(x:ℝ)^3)^2) := by ring
       _≤_ := lower

end Arxiv.«2501.03234».ThetaThreePrimeGapWindow
#print axioms Arxiv.«2501.03234».ThetaThreePrimeGapWindow.count_limit
#print axioms Arxiv.«2501.03234».ThetaThreePrimeGapWindow.finite
