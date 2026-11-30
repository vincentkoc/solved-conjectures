import PittelPackedStatistics

/-! # Concentration of the three counts in the rank obstruction -/

open scoped ENNReal
open Finset MeasureTheory ProbabilityTheory StableMarriage
namespace Arxiv.«2406.10319».RankCollisions

noncomputable def edgeMean (n : ℕ) (p : unitInterval) : ℝ := (n:ℝ)^2 * p
noncomputable def idleMean (n : ℕ) (p : unitInterval) : ℝ := n*(1-(p:ℝ))^n
noncomputable def absentMean (n : ℕ) (p : unitInterval) : ℝ := n*(1-activeProb n p/n)^n

theorem rows_measure (n : ℕ) (p : unitInterval) (S : Set (Profile n × Admissibility n)) :
    rowsLaw n p ((assemble n) ⁻¹' S) = marketLaw n p S := by
  rw [← market_rows,Measure.map_apply (measurable_of_finite _) S.toFinite.measurableSet]
  rfl

theorem edge_deviation (n : ℕ) (p : unitInterval) {z : ℝ} (hz : 0 < z) :
    rowsLaw n p {x | z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|} ≤
      ENNReal.ofReal (edgeMean n p/z^2) := by
  let bad : Set (Admissibility n) := {A | z ≤ |(edgeCount A:ℝ)-edgeMean n p|}
  have eq : {x | z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|} =
      (assemble n) ⁻¹' (Set.univ ×ˢ bad) := by ext x; simp [bad]
  rw [eq,rows_measure,marketLaw,Measure.prod_prod,measure_univ,one_mul]
  have b := coordinate_deviation (I:=Fin n × Fin n) (bernoulliMeasure true false p) {true} hz
  have hit : (bernoulliMeasure true false p).real {true} = (p:ℝ) := by simp
  simpa only [bad,edge_stat,hit,edgeMean,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    sq,Admissibility.law] using b

theorem idle_deviation (n : ℕ) (p : unitInterval) {z : ℝ} (hz : 0 < z) :
    rowsLaw n p {x | z ≤ |eventCount (coordinate (labelEvent none)) x-idleMean n p|} ≤
      ENNReal.ofReal (idleMean n p/z^2) := by
  simpa only [rowsLaw,idleMean,no_choice,Fintype.card_fin] using
    coordinate_deviation (I:=Fin n) (rowLaw n p) (labelEvent none) hz

theorem absent_deviation (n : ℕ) (p : unitInterval) {z : ℝ} (hz : 0 < z) :
    rowsLaw n p {x | z ≤ |eventCount absent x-absentMean n p|} ≤
      ENNReal.ofReal (absentMean n p/z^2) := by
  simpa only [absentMean,absent_mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    event_deviation (rowsLaw n p) absent (fun _ _ h => absent_neg_corr p h) hz

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.rows_measure
#print axioms Arxiv.«2406.10319».RankCollisions.edge_deviation
#print axioms Arxiv.«2406.10319».RankCollisions.idle_deviation
#print axioms Arxiv.«2406.10319».RankCollisions.absent_deviation
