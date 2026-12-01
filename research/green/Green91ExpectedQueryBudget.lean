import Green91SubquadraticBisectionQueries
import Green91TruncatedEdgeQueries

/-! # A lower bound in terms of the actual expected number of distinct edge queries -/

open Finset Real Filter Green91AdaptiveQueryLowerBound Green91BisectionQueryRates
open Green91QueryTailConstants Green91AdaptiveQueryCylinder Green91RepeatedEdgeQueries
open Green91FairTranscriptBudget Green91UniformGraphCube Green91SubquadraticBisectionQueries
open Green91TruncatedEdgeQueries Green91UniformTranscriptTail Green91ConditionalFriendlyMean
open scoped Classical Topology

namespace Green91ExpectedQueryBudget

noncomputable def graphQueries {n : ℕ} (T : Algorithm n) (G : SimpleGraph (Fin n)) : ℕ :=
  visited G.edgeFinset (prune T (edges n) ∅)

/-- Average the number of distinct queries actually made over the uniform random graph. -/
noncomputable def expectedQueries {n : ℕ} (T : Algorithm n) : ℝ :=
  cube (edges n) ∅ (fun A => (graphQueries T (SimpleGraph.fromEdgeSet (A : Set _)) : ℝ))

theorem expected_nonneg {n : ℕ} (T : Algorithm n) : 0 ≤ expectedQueries T := by
  unfold expectedQueries cube
  positivity

theorem literal_flag (n : ℕ) (P : SimpleGraph (Fin n) → Prop) :
    (Green91.prob n P).toReal = cube (edges n) ∅ (fun A => flag (P (SimpleGraph.fromEdgeSet (A : Set _)))) := by
  rw [literal_cube]
  congr 1

theorem expected_failure {n : ℕ} (hn : 2 ≤ n) (T : Algorithm n) {η : ℝ} (hp : 0 < η) :
    (Green91.prob n (succeeds T ((1/2+η)*n))).toReal ≤
      error η n + expectedQueries T / ((scale η)^2*(n:ℝ)^2) := by
  classical
  let D := (scale η)^2*(n:ℝ)^2
  let k := ⌊D⌋₊
  let b := (1/2+η)*(n:ℝ)
  let S : Algorithm n := truncate ∅ k (prune T (edges n) ∅)
  have dpos : 0 < D := by
    have hc := scale_pos hp
    have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    exact mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos hx)
  have lim : (distinctQueries S : ℝ) ≤ D :=
    (Nat.cast_le.2 ((distinct_le_depth S).trans (limited _ _ _))).trans (Nat.floor_le dpos.le)
  have cap := finite_failure hn S η hp lim
  rw [literal_flag] at cap ⊢
  have pt (G : SimpleGraph (Fin n)) :
      flag (succeeds T b G) ≤ flag (succeeds S b G)+(graphQueries T G:ℝ)/D := by
    by_cases h : graphQueries T G ≤ k
    · have o : output S G = output T G := by
        rw [←output_prune T G]
        exact kept G.edgeFinset ∅ k (prune T (edges n) ∅) [] h
      have eq : succeeds T b G ↔ succeeds S b G := by unfold Green91AdaptiveQueryLowerBound.succeeds;rw [o]
      rw [propext eq]
      exact le_add_of_nonneg_right (div_nonneg (by positivity) dpos.le)
    · have hc : D ≤ (graphQueries T G:ℝ) := (Nat.lt_of_floor_lt (lt_of_not_ge h)).le
      have H := (one_le_div dpos).2 hc
      by_cases yes : succeeds T b G <;> by_cases no : succeeds S b G <;> simp [flag,yes,no] <;> linarith
  have av := cube_mono (edges n) (∅ : Finset (Sym2 (Fin n))) (f := fun A =>
    flag (succeeds T b (SimpleGraph.fromEdgeSet (A : Set _))))
    (g := fun A => flag (succeeds S b (SimpleGraph.fromEdgeSet (A : Set _)))+
      (graphQueries T (SimpleGraph.fromEdgeSet (A : Set _)):ℝ)/D)
    (fun A _ => pt _)
  apply av.trans
  change _ ≤ error η n+expectedQueries T/D
  rw [show cube (edges n) ∅ (fun A => flag (succeeds S b (SimpleGraph.fromEdgeSet (A : Set _)))+
      (graphQueries T (SimpleGraph.fromEdgeSet (A : Set _)):ℝ)/D) =
      cube (edges n) ∅ (fun A => flag (succeeds S b (SimpleGraph.fromEdgeSet (A : Set _))))+
      expectedQueries T/D by
        simp only [cube,expectedQueries,Finset.sum_add_distrib,←Finset.sum_div];ring]
  exact add_le_add cap le_rfl

#print axioms expected_failure
end Green91ExpectedQueryBudget
