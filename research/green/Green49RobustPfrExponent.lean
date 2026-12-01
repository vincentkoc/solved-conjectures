import Green49DyadicLogCertificate
import Green49HammingDoublingRate

/-! # An exponent obstruction for positive-fraction polynomial Freiman–Ruzsa covers -/

open Filter Finset Real
open scoped Classical Topology Pointwise

namespace Green49RobustPfrExponent

open Green49CosetInformationSets Green49BallCoordinateSections Green49LiteralBallBudget
open Green49PartialCosetMaximum Green49BallCoverThreshold Green49PartialCoverConfidence
open Green49RoundedShellBudgets Green49HammingDoublingRate

/-- Even on a single Hamming-ball sequence, a partial cover of polynomial cost has a
necessary exponent determined by the two entropy rates. -/
theorem along_balls (R : ℕ → ℕ) {p η C c : ℝ} (pp : 0<p) (ph : p<1/4)
    (ep : 0<η) (e1 : η≤1) (cp : 0<C)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p))
    (cover : ∀ᶠ n in atTop, ∃ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)),
      Nat.card W ≤ (ball n (R n)).card ∧ (T.card:ℝ) ≤ C*(doubling n (R n))^c ∧
      η*(ball n (R n)).card ≤ (hits W T (R n):ℝ)) :
    threshold p ≤ c*(binEntropy (2*p)-binEntropy p) := by
  let a := η/2
  have ap : 0<a := by dsimp [a]; linarith
  have a1 : a<1 := by dsimp [a]; linarith
  have small := positive_fraction_rate R pp (by linarith) ap a1 radius
  have grow := Green49HammingDoublingRate.rate R pp ph radius
  have const : Tendsto (fun n : ℕ => log C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := const.add (grow.const_mul c)
  rw [zero_add] at lim
  apply le_of_tendsto_of_tendsto small lim
  filter_upwards [cover] with n hn
  obtain ⟨W,T,size,budget,covered⟩ := hn
  have reduced : a*(ball n (R n)).card ≤ (hits W T (R n):ℝ) := by
    apply le_trans _ covered
    exact mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (Nat.cast_nonneg _)
  have cost := (minimum_iff n (R n) T.card a1.le).mpr ⟨W,T,size,le_rfl,reduced⟩
  have pos : (0:ℝ)<(minimum n (allowedRank n (R n)) (R n) a:ℝ) := by
    exact_mod_cast minimum_pos (rank_fits _ _) (R n) ap a1.le
  have h := log_le_log pos ((by exact_mod_cast cost : (minimum n (allowedRank n (R n)) (R n) a:ℝ)
    ≤ T.card).trans budget)
  have dp : 0<doubling n (R n) := zero_lt_one.trans_le (doubling_ge_one _ _)
  rw [log_mul cp.ne' (rpow_pos_of_pos dp c).ne', log_rpow dp] at h
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

/-- The original Green 49 hypotheses, with a size cap allowing a fixed positive fraction. -/
def CoversFraction (η C c : ℝ) : Prop :=
  ∀ n (A : Finset (𝔽₂ n)), A.Nonempty → ∀ K ≥ (1:ℝ), ((A+A).card:ℝ) ≤ K*A.card →
    ∃ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)), Nat.card W ≤ A.card ∧
      (T.card:ℝ) ≤ C*K^c ∧ η*A.card ≤ ((A.filter (fun x => x ∈ (T : Set (𝔽₂ n))+W)).card:ℝ)

/-- Covering proportion one is equivalent to the original set inclusion, for each exponent and constant. -/
theorem full_iff (C c : ℝ) : CoversFraction 1 C c ↔
    ∀ n (A : Finset (𝔽₂ n)), A.Nonempty → ∀ K ≥ (1:ℝ), ((A+A).card:ℝ) ≤ K*A.card →
      ∃ (W : Submodule F (𝔽₂ n)) (T : Finset (𝔽₂ n)), Nat.card W ≤ A.card ∧
        (T.card:ℝ) ≤ C*K^c ∧ (A : Set (𝔽₂ n)) ⊆ (T : Set (𝔽₂ n))+W := by
  constructor
  · intro h n A ne K kp small
    obtain ⟨W,T,ws,ts,hits⟩ := h n A ne K kp small
    refine ⟨W,T,ws,ts,?_⟩
    rw [one_mul] at hits
    have full := eq_of_subset_of_card_le (filter_subset (fun x => x ∈ (T : Set (𝔽₂ n))+W) A)
      (by exact_mod_cast hits)
    exact filter_eq_self.mp full
  · intro h n A ne K kp small
    obtain ⟨W,T,ws,ts,sub⟩ := h n A ne K kp small
    exact ⟨W,T,ws,ts,by rw [filter_eq_self.mpr (fun _ ha => sub ha),one_mul]⟩

/-- A universal positive-fraction estimate has exponent strictly above 1.22668,
even with an arbitrary positive leading constant. -/
theorem necessary {η C c : ℝ} (ep : 0<η) (e1 : η≤1) (cp : 0<C) (h : CoversFraction η C c) :
    (1.22668:ℝ)<c := by
  let p : ℝ := 1/144
  let R := rounded p
  have pp : 0<p := by norm_num [p]
  have ph : p<1/4 := by norm_num [p]
  have radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p) := floor_ratio pp id tendsto_id
  have eq := along_balls R pp ph ep e1 cp radius (Eventually.of_forall (fun n => by
    have V := ball_pos n (R n)
    apply h n (ball n (R n)) (card_pos.mp V) (doubling n (R n)) (doubling_ge_one _ _)
    unfold doubling
    rw [div_mul_cancel₀ _ (by exact_mod_cast V.ne')]))
  have gain : (1.22668:ℝ)*(binEntropy (2*p)-binEntropy p) <
      c*(binEntropy (2*p)-binEntropy p) := Green49DyadicLogCertificate.certified.trans_le eq
  have diff : 0<binEntropy (2*p)-binEntropy p := sub_pos.mpr
    (binEntropy_strictMonoOn (show p ∈ Set.Icc 0 (2:ℝ)⁻¹ by norm_num [p])
      (show 2*p ∈ Set.Icc 0 (2:ℝ)⁻¹ by norm_num [p]) (by linarith))
  by_contra! hle
  exact gain.not_ge (mul_le_mul_of_nonneg_right hle diff.le)

end Green49RobustPfrExponent

#print axioms Green49RobustPfrExponent.along_balls
#print axioms Green49RobustPfrExponent.full_iff
#print axioms Green49RobustPfrExponent.necessary
