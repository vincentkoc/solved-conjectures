import ThetaHardyPredictionPolarity
import ThetaHardyTrimmedInjection

/-! On the trimmed hyperbola arithmetic polarity reads the actual sign, with a cardinal cost for the discarded labels. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyTrimmedPolarity
open ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaHardyQuarterLabels
open ThetaHardyThresholdSandwich ThetaPrimitiveHardyInjection ThetaHardySignedTailCounts
open ThetaExtremeHardyLabels ThetaHardyRowPrediction ThetaHardyPredictionPolarity ThetaHardyThinPairs
open ThetaRationalRows (row)

theorem discrepancy {p H K : ℕ} [Fact p.Prime] (odd : p%2=1) (b : H<p) (k : 0<K)
    (inj : 2*(H/K)^2<p) (high : allowance H K<(p:ℝ)/H) (neg : Bool) :
    |(((predicted p H).filter (positiveTest p neg)).card:ℝ)-(selected p H neg).card|≤2*H*K := by
  have good (u v : ℕ) (z : (u,v)∈labels H) (clear : (u,v)∉thin H K) :
      positiveTest p neg (rowIndex p (u,v)) ↔ polarity p (u,v)=signValue neg := by
    obtain ⟨hu,hv,ou,ov,c,prod⟩ := spec.mp z
    have e := approximate odd b k z clear
    have h := div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by exact_mod_cast Nat.mul_pos hu.1 hv.1 : 0<((u*v:ℕ):ℝ))
      (by exact_mod_cast prod : ((u*v:ℕ):ℝ)≤H)
    have pos : 0<(row (slope p u v):ℝ) := by linarith only [h,high,(abs_le.mp e).1]
    unfold positiveTest
    rw [source_value odd,Int.cast_mul,signed odd b z]
    rcases dichotomy (Fact.out : p.Prime) b z with eq|eq <;> cases neg <;>
      norm_num [eq,signValue,pos,not_lt_of_ge pos.le]

  let T := thin H K
  let J := labels H \ T
  let D := J.filter fun z => positiveTest p neg (rowIndex p z)
  let A := (labels H).filter fun z => positiveTest p neg (rowIndex p z)
  let B := selected p H neg
  have agree {z : ℕ×ℕ} (j : z∈J) : positiveTest p neg (rowIndex p z) ↔ polarity p z=signValue neg := by
    obtain ⟨u,v⟩ := z
    exact good u v (mem_sdiff.mp j).1 (mem_sdiff.mp j).2
  have da : D⊆A := by
    intro z h
    obtain ⟨j,test⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_sdiff.mp j).1,test⟩
  have db : D⊆B := by
    intro z h
    obtain ⟨j,test⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_sdiff.mp j).1,(agree j).mp test⟩
  have ax : A⊆D∪T := by
    intro z h
    by_cases t : z∈T
    · exact mem_union_right _ t
    obtain ⟨x,a⟩ := mem_filter.mp h
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨x,t⟩,a⟩)
  have bx : B⊆D∪T := by
    intro z h
    by_cases t : z∈T
    · exact mem_union_right _ t
    obtain ⟨x,a⟩ := mem_filter.mp h
    have j : z∈J := mem_sdiff.mpr ⟨x,t⟩
    exact mem_union_left _ (mem_filter.mpr ⟨j,(agree j).mpr a⟩)
  have lo := card_le_card (image_subset_image (f:=rowIndex p) da)
  have di := (ThetaHardyTrimmedInjection.trimmed k b inj).mono (show (D:Set (ℕ×ℕ))⊆↑J from fun _ h => (mem_filter.mp h).1)
  rw [card_image_of_injOn di] at lo
  have hi : (A.image (rowIndex p)).card≤D.card+T.card := card_image_le.trans ((card_le_card ax).trans (card_union_le ..))
  have lb := card_le_card db
  have ub := (card_le_card bx).trans (card_union_le ..)
  have t : T.card≤2*H*K := size H K
  rw [predicted_prime,filter_image,abs_le]
  change -(2*(H:ℝ)*K)≤((A.image (rowIndex p)).card:ℝ)-B.card ∧ ((A.image (rowIndex p)).card:ℝ)-B.card≤2*H*K
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show B.card≤(A.image (rowIndex p)).card+2*H*K by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show (A.image (rowIndex p)).card≤2*H*K+B.card by omega)

end Arxiv.«2501.03234».ThetaHardyTrimmedPolarity
#print axioms Arxiv.«2501.03234».ThetaHardyTrimmedPolarity.discrepancy
