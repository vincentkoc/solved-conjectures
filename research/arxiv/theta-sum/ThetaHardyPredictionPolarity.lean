import ThetaHardyBoundaryPrediction

/-! A prediction's signed rows are read from reciprocal congruences on the primitive hyperbola. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPredictionPolarity
open ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaHardyQuarterLabels
open ThetaHardyThresholdSandwich ThetaPrimitiveHardyInjection ThetaHardySignedTailCounts
open ThetaExtremeHardyLabels ThetaHardyRowPrediction ThetaHardyFareyEstimate
open ThetaRationalRows (row)

def selected (p H : ℕ) (neg : Bool) := (labels H).filter fun z => polarity p z=signValue neg
def positiveTest (p : ℕ) (neg : Bool) (h : ℕ) := 0< signValue neg*(S' h p:ℝ)
instance (p : ℕ) (neg : Bool) : DecidablePred (positiveTest p neg) := Classical.decPred _

theorem actual (p : ℕ) {y : ℝ} (hy : 0≤y) (neg : Bool) :
    (above p y).filter (positiveTest p neg)=aboveSign p y neg := by
  ext h
  cases neg <;> simp only [above,aboveSign,mem_filter,positiveTest,signValue,Bool.false_eq_true,if_false,if_true,
    one_mul,neg_one_mul,lt_abs] <;> constructor
  all_goals (rintro h; grind)

theorem predicted_filter {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (lp : H≤p.sqrt) (inj : 2*H^2<p)
    (high : (cost p:ℝ)<(p:ℝ)/H) (neg : Bool) :
    ((predicted p H).filter (positiveTest p neg)).card=(selected p H neg).card := by
  have pp := (Fact.out : p.Prime).pos
  have b := lp.trans_lt (Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt)
  have good (u v : ℕ) (z : (u,v)∈labels H) :
      positiveTest p neg (rowIndex p (u,v)) ↔ polarity p (u,v)=signValue neg := by
    obtain ⟨hu,hv,ou,ov,c,prod⟩ := spec.mp z
    have e := uniform odd hu.1 (hu.2.trans lp) hv.1 (hv.2.trans lp) c
    rw [if_pos ⟨ou,ov⟩] at e
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by exact_mod_cast Nat.mul_pos hu.1 hv.1 : 0<((u*v:ℕ):ℝ))
      (by exact_mod_cast prod : ((u*v:ℕ):ℝ)≤H)
    have pos : 0<(row (slope p u v):ℝ) := by linarith only [h,high,(abs_le.mp e).1]
    unfold positiveTest
    rw [source_value odd,Int.cast_mul,signed odd b z]
    rcases dichotomy (Fact.out : p.Prime) b z with eq|eq <;> cases neg <;>
      norm_num [eq,signValue,pos,not_lt_of_ge pos.le]
  rw [predicted_prime,filter_image]
  have eq : (labels H).filter (fun z => positiveTest p neg (rowIndex p z))=selected p H neg := by
    ext z
    obtain ⟨u,v⟩ := z
    simp only [selected,mem_filter]
    exact and_congr_right fun hz => good u v hz
  rw [eq]
  exact card_image_of_injOn ((injective_of_small b inj).mono (filter_subset ..))

#print axioms actual
#print axioms predicted_filter
end Arxiv.«2501.03234».ThetaHardyPredictionPolarity
