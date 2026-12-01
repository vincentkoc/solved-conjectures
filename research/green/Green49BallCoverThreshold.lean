import Green49PartialCoverConfidence
import Green49BallBudgetRates

/-! # The partial-cover threshold with the original Green 49 subspace budget -/

open Filter Finset Real
open scoped Topology Classical Pointwise

namespace Green49BallCoverThreshold

open Green49CosetInformationSets Green49BallCoordinateSections Green49PartialCosetMaximum
open Green49LiteralBallBudget Green49BallBudgetRates Green49BallShellConcentration
open Green49PartialCoverConfidence Green49BinomialModeBounds Green49OutsideShellProfile
open Green49RoundedShellBudgets

/-- Under the literal subgroup-size budget the threshold is measured in nats per coordinate. -/
noncomputable def threshold (p : ℝ) := (1-binEntropy p/log 2)*binEntropy p

/-- The cardinality of the best permitted cover attains the threshold even for a fixed fraction. -/
theorem positive_fraction_rate (R : ℕ → ℕ) {p η : ℝ} (pp : 0<p) (ph : p<1/2)
    (ep : 0<η) (e1 : η<1) (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n => log (minimum n (allowedRank n (R n)) (R n) η)/n) atTop (𝓝 (threshold p)) := by
  obtain ⟨bp,block⟩ := complement_rate R pp ph radius
  exact rate R _ pp ph bp ep e1 (fun n => rank_fits _ _) radius block

/-- The integer minimum uses exactly the subgroup size, translate budget and sum convention
of the pinned declaration, with a lower bound on the number of covered points. -/
theorem minimum_iff (n r m : ℕ) {η : ℝ} (cap : η≤1) :
    minimum n (allowedRank n r) r η ≤ m ↔
      ∃ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)), Nat.card W ≤ (ball n r).card ∧
        T.card ≤ m ∧ η*(ball n r).card ≤ (hits W T r:ℝ) := by
  obtain ⟨ub,lb⟩ := exact_budget n r m
  have vp : (0:ℝ)<volume n r := by exact_mod_cast Green49EntropyVolumeLimits.volume_pos n r
  constructor
  · intro h
    have fh := (feasible (rank_fits n r) r cap).trans (fraction_mono _ _ _ h)
    obtain ⟨W,T,small,size,eq⟩ := lb
    refine ⟨W,T,small,size,?_⟩
    rw [eq,ball_count]
    exact (le_div_iff₀ vp).mp fh
  · rintro ⟨W,T,small,size,covered⟩
    apply Nat.sInf_le (s := {j : ℕ | η≤fraction n (allowedRank n r) r j})
    apply (le_div_iff₀ vp).mpr
    rw [ball_count] at covered
    exact covered.trans (by exact_mod_cast ub W T small size)

/-- Away from the threshold, the optimal covered proportion tends to zero or to one. -/
theorem zero_one (R M : ℕ → ℕ) {p t : ℝ} (pp : 0<p) (ph : p<1/2)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) (mp : ∀ᶠ n in atTop, 0<M n)
    (budget : Tendsto (fun n => log (M n)/n) atTop (𝓝 t)) :
    let f := fun n => fraction n (allowedRank n (R n)) (R n) (M n)
    (t<threshold p → Tendsto f atTop (𝓝 0)) ∧
    (threshold p<t → Tendsto f atTop (𝓝 1)) := by
  let f := fun n => fraction n (allowedRank n (R n)) (R n) (M n)
  have nn (n) : 0≤f n := by dsimp [f,fraction]; positivity
  have cap (n) : f n≤1 := fraction_le_one (rank_fits _ _) _ _
  constructor
  · intro below
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n => ha.trans_le (nn n))
    · intro a ha
      let η := min (a/2) (1/2)
      have ep : 0<η := lt_min (by linarith) (by norm_num)
      have e1 : η<1 := (min_le_right ..).trans_lt (by norm_num)
      have ea : η<a := (min_le_left ..).trans_lt (by linarith)
      have limit := positive_fraction_rate R pp ph ep e1 radius
      filter_upwards [budget.eventually_lt limit below,mp,eventually_gt_atTop (0:ℕ)] with n h mn hn
      apply lt_of_le_of_lt _ ea
      by_contra! cover
      have size : minimum n (allowedRank n (R n)) (R n) η ≤ M n :=
        Nat.sInf_le (s := {m : ℕ | η≤fraction n (allowedRank n (R n)) (R n) m}) cover.le
      exact h.not_ge (div_le_div_of_nonneg_right (log_le_log
        (by exact_mod_cast minimum_pos (rank_fits n _) (R n) ep e1.le) (by exact_mod_cast size)) (Nat.cast_nonneg n))
  · intro above
    apply tendsto_order.mpr
    constructor
    · intro a ha
      let η := max ((a+1)/2) (1/2)
      have ep : 0<η := lt_of_lt_of_le (by norm_num) (le_max_right ..)
      have e1 : η<1 := max_lt (by linarith) (by norm_num)
      have ea : a<η := lt_of_lt_of_le (by linarith) (le_max_left ..)
      have limit := positive_fraction_rate R pp ph ep e1 radius
      filter_upwards [limit.eventually_lt budget above,mp,eventually_gt_atTop (0:ℕ)] with n h mn hn
      have size : minimum n (allowedRank n (R n)) (R n) η ≤ M n := by
        by_contra! small
        exact h.not_ge (div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast mn)
          (by exact_mod_cast small.le)) (Nat.cast_nonneg n))
      exact ea.trans_le ((feasible (rank_fits n _) (R n) e1.le).trans (fraction_mono _ _ _ size))
    · intro b hb
      exact Eventually.of_forall (fun n => (cap n).trans_lt hb)

end Green49BallCoverThreshold

#print axioms Green49BallCoverThreshold.minimum_iff
#print axioms Green49BallCoverThreshold.positive_fraction_rate
#print axioms Green49BallCoverThreshold.zero_one
