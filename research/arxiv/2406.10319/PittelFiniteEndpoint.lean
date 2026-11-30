import PittelCountDeviations

/-! # A finite probability bound for the original hyperbola event -/

open MeasureTheory ProbabilityTheory StableMarriage
open scoped ENNReal
namespace Arxiv.«2406.10319».RankCollisions

theorem occupancy_bounds {n : ℕ} (hn : 0 < n) (p : unitInterval) :
    0 ≤ idleMean n p ∧ idleMean n p ≤ n ∧ 0 ≤ absentMean n p ∧ absentMean n p ≤ n := by
  have h : 0 ≤ 1-(p:ℝ) := sub_nonneg.mpr p.2.2
  have h' : 1-(p:ℝ) ≤ 1 := sub_le_self _ p.2.1
  have a0 : 0 ≤ activeProb n p := sub_nonneg.mpr (pow_le_one₀ h h')
  have a1 : activeProb n p ≤ 1 := sub_le_self _ (pow_nonneg h _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
  have b0 : 0 ≤ 1-activeProb n p/n := sub_nonneg.mpr
    ((div_le_one (by positivity : (0:ℝ)<n)).mpr (a1.trans hn'))
  have b1 : 1-activeProb n p/n ≤ 1 := sub_le_self _ (div_nonneg a0 (by positivity))
  unfold idleMean absentMean
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity) (pow_le_one₀ h h'),
    by positivity,mul_le_of_le_one_right (by positivity) (pow_le_one₀ b0 b1)⟩

theorem finite_endpoint {n : ℕ} (hn : 0 < n) (p : unitInterval) (ε : ℝ) {z : ℝ} (hz : 0 < z)
    (gap : edgeMean n p + idleMean n p - absentMean n p + 3*z ≤
      (3/2-ε)*Real.sqrt ((p:ℝ)*(n:ℝ)^3)) :
    marketLaw n p (hyperbolaEvent n p ε) ≤
      ENNReal.ofReal ((edgeMean n p + idleMean n p + absentMean n p)/z^2) := by
  let E : Set (Rows n) := {x | z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|}
  let I : Set (Rows n) := {x | z ≤ |eventCount (coordinate (labelEvent none)) x-idleMean n p|}
  let Z : Set (Rows n) := {x | z ≤ |eventCount absent x-absentMean n p|}
  have cover : (assemble n) ⁻¹' hyperbolaEvent n p ε ⊆ (E ∪ I) ∪ Z := by
    intro x hx
    by_contra miss
    have m : (x ∉ E ∧ x ∉ I) ∧ x ∉ Z := by simpa only [Set.mem_union,not_or] using miss
    have mrow := m.1
    have mcol := m.2
    change ¬ z ≤ |eventCount absent x-absentMean n p| at mcol
    change (¬ z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|) ∧
      (¬ z ≤ |eventCount (coordinate (labelEvent none)) x-idleMean n p|) at mrow
    have e := (abs_lt.mp (lt_of_not_ge mrow.1)).2
    have i := (abs_lt.mp (lt_of_not_ge mrow.2)).2
    have v := (abs_lt.mp (lt_of_not_ge mcol)).1
    linarith only [packed_endpoint x hx,gap,e,i,v]
  let μ := rowsLaw n p
  have b : μ ((E ∪ I) ∪ Z) ≤ (μ E + μ I) + μ Z :=
    (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have e0 : 0 ≤ edgeMean n p := mul_nonneg (sq_nonneg _) p.2.1
  obtain ⟨i0,_,v0,_⟩ := occupancy_bounds hn p
  rw [← rows_measure]
  refine ((measure_mono cover).trans b).trans ?_
  have combine := add_le_add (add_le_add (edge_deviation n p hz) (idle_deviation n p hz))
    (absent_deviation n p hz)
  rw [add_div,add_div,ENNReal.ofReal_add (add_nonneg (div_nonneg e0 (sq_nonneg _))
    (div_nonneg i0 (sq_nonneg _))) (div_nonneg v0 (sq_nonneg _)),
    ENNReal.ofReal_add (div_nonneg e0 (sq_nonneg _)) (div_nonneg i0 (sq_nonneg _))]
  exact combine

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.occupancy_bounds
#print axioms Arxiv.«2406.10319».RankCollisions.finite_endpoint
