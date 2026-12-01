import Green91BisectionQueryRates
import Green91RepeatedEdgeQueries

/-! # Subquadratic adaptive query algorithms fail to find highly friendly bisections -/

open Finset Filter Asymptotics Green91AdaptiveQueryLowerBound Green91BisectionQueryRates
open Green91QueryTailConstants Green91AdaptiveQueryCylinder Green91RepeatedEdgeQueries
open Green91FairTranscriptBudget Green91UniformGraphCube
open scoped Topology Classical ENNReal

namespace Green91SubquadraticBisectionQueries

noncomputable def distinctQueries {n : ℕ} (T : Algorithm n) : ℕ :=
  depth (prune T (edges n) ∅)

theorem distinct_le_depth {n : ℕ} (T : Algorithm n) : distinctQueries T ≤ depth T :=
  depth_le T _ _

theorem output_prune {n : ℕ} (T : Algorithm n) (G : SimpleGraph (Fin n)) :
    output (prune T (edges n) ∅) G = output T G := by
  unfold output
  exact same_output T (edges n) ∅ G.edgeFinset (by simp)
    (by rw [Finset.union_empty];intro e he
        change e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset
        rw [SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_top]
        exact SimpleGraph.not_isDiag_of_mem_edgeFinset he) [] []

theorem finite_failure {n : ℕ} (hn : 2 ≤ n) (T : Algorithm n) (η : ℝ) (hp : 0 < η)
    (budget : (distinctQueries T : ℝ) ≤ (scale η)^2*(n:ℝ)^2) :
    (Green91.prob n (succeeds T ((1/2+η)*n))).toReal ≤ error η n := by
  have h := uniform hn (prune T (edges n) ∅) (pruned_fresh _ _ _) η hp budget
  have eqs : succeeds (prune T (edges n) ∅) ((1/2+η)*n) = succeeds T ((1/2+η)*n) := by
    funext G
    unfold Green91AdaptiveQueryLowerBound.succeeds
    rw [output_prune]
  rwa [eqs] at h

theorem failure_limit (T : ∀ n, Algorithm n) (η : ℝ) (hp : 0<η)
    (budget : ∀ᶠ n : ℕ in atTop, (distinctQueries (T n) : ℝ) ≤ (scale η)^2*(n:ℝ)^2) :
    Tendsto (fun n => Green91.prob n (succeeds (T n) ((1/2+η)*n))) atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_zero_iff (fun n => by unfold Green91.prob;finiteness)).1
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    _ (error_tends_to_zero hp)
  filter_upwards [eventually_ge_atTop 2,budget] with n hn hq
  exact finite_failure hn (T n) η hp hq

theorem subquadratic (T : ∀ n, Algorithm n)
    (queries : (fun n => (distinctQueries (T n) : ℝ)) =o[atTop] (fun n => (n:ℝ)^2))
    {η : ℝ} (hp : 0<η) :
    Tendsto (fun n => Green91.prob n (succeeds (T n) ((1/2+η)*n))) atTop (𝓝 0) := by
  apply failure_limit T η hp
  have h := queries.bound (sq_pos_of_pos (scale_pos hp))
  filter_upwards [h] with n hn
  simpa [Real.norm_eq_abs,abs_of_nonneg] using hn

#print axioms subquadratic
end Green91SubquadraticBisectionQueries
