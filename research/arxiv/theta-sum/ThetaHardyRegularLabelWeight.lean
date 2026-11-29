import ThetaHardyWeightedQuarterTails
import ThetaHardyQuarterPrimeExamples

/-! On regular progressions the abundant sign has at least three quarters of the reciprocal label mass. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyRegularLabelWeight
open ThetaHardySignedLabelWeight ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass
open ThetaHardySharpQuarterLabels ThetaHardyQuarterLabels ThetaHyperbolaLogMass
open ThetaHardyExtremeCutoff ThetaSignedExtremeSpectrum

lemma restrict {p H n : ℕ} (h : eligible p H) (hn : 0<n) (hi : n≤H) : eligible p n := by
  refine ⟨hn,hi.trans h.2.1,?_⟩
  exact (Nat.mul_le_mul_left (cost p) (Nat.mul_le_mul (by omega) (by omega))).trans_lt h.2.2

theorem abundant_weight {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (he : eligible p H) (neg : Bool)
    (hr : regular p H neg) :
    3*W H-12*(2+level H) ≤ 4*mass (indicator p neg) H := by
  apply transfer he.1
  intro n hn
  by_cases hz : n=0
  · subst n;simp [labels,number]
  have en := restrict he (Nat.pos_of_ne_zero hz) hn
  have pH := en.2.1.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have reg : regular p n neg := fun b hb ho => hr b (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans hn⟩) ho
  have sub : abundant p n neg ⊆ (labels n).filter (fun z => ThetaHardyWedgeCounts.polarity p z=signValue neg) :=
    fun _ hw => mem_filter.mpr (common hp en neg reg hw)
  have h := size (Fact.out : p.Prime) pH neg
  rw [number_indicator]
  have c := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub)
  linarith only [c,h,Nat.cast_nonneg (α:=ℝ) n]

#print axioms abundant_weight
end Arxiv.«2501.03234».ThetaHardyRegularLabelWeight
