import Green49RoundedShellBudgets

/-! # Sharp positive-fraction translate cost and the zero-one threshold -/

open Filter Finset Real Set
open scoped Classical Topology Pointwise
namespace Green49PartialCoverConfidence

open Green49CosetInformationSets Green49PartialCosetMaximum Green49BallCoordinateSections
open Green49BallWeightProfile Green49OutsideShellProfile Green49BallShellConcentration
open Green49RoundedShellBudgets Green49EntropyVolumeLimits Green49BinomialModeBounds

theorem subcritical_test {p t β : ℝ} (pp : 0<p) (lt : t<β*binEntropy p) :
    ∃ q : ℝ, 0<q ∧ q<p ∧ t<β*binEntropy q := by
  have h : ∀ᶠ q in 𝓝 p, t<β*binEntropy q :=
    (continuous_const.mul binEntropy_continuous).continuousAt.eventually (lt_mem_nhds lt)
  have near := h.filter_mono (nhdsWithin_le_nhds (s := Iio p))
  have zero := (lt_mem_nhds pp).filter_mono (nhdsWithin_le_nhds (s := Iio p))
  obtain ⟨q, hq, h0, hlt⟩ := (near.and (zero.and (self_mem_nhdsWithin : Iio p ∈ 𝓝[<] p))).exists
  exact ⟨q,h0,hlt,hq⟩

theorem supercritical_test {p t β : ℝ} (ph : p<1/2) (lt : β*binEntropy p<t) :
    ∃ q : ℝ, p<q ∧ q<1/2 ∧ β*binEntropy q<t := by
  have h : ∀ᶠ q in 𝓝 p, β*binEntropy q<t :=
    (continuous_const.mul binEntropy_continuous).continuousAt.eventually (gt_mem_nhds lt)
  have near := h.filter_mono (nhdsWithin_le_nhds (s := Ioi p))
  have half := (gt_mem_nhds ph).filter_mono (nhdsWithin_le_nhds (s := Ioi p))
  obtain ⟨q, hq, hh, hlt⟩ := (near.and (half.and (self_mem_nhdsWithin : Ioi p ∈ 𝓝[>] p))).exists
  exact ⟨q,hlt,hh,hq⟩

/-- The least translate budget for covering proportion `η` at rank at most `d`. -/
noncomputable def minimum (n d r : ℕ) (η : ℝ) := sInf {m : ℕ | η≤fraction n d r m}

theorem feasible {n d : ℕ} (hd : d≤n) (r : ℕ) {η : ℝ} (cap : η≤1) :
    η≤fraction n d r (minimum n d r η) := by
  apply Nat.sInf_mem (s := {m : ℕ | η≤fraction n d r m})
  obtain ⟨J,_,dim⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hd)
  have full : lowerSet J r r = ball n r := by
    apply filter_eq_self.mpr
    intro x hx
    have small := (mem_filter.mp hx).2
    rw [weight_split J x] at small
    omega
  refine ⟨volume (n-d) r, cap.trans ?_⟩
  have h := complete_shell J r r
  rw [full, ball_count, dim] at h
  simp [fraction, ←h, (show (volume n r:ℝ)≠0 by exact_mod_cast (volume_pos n r).ne')]

theorem minimum_pos {n d : ℕ} (hd : d≤n) (r : ℕ) {η : ℝ} (hp : 0<η) (cap : η≤1) :
    0 < minimum n d r η := by
  have h := feasible hd r cap
  by_contra! hz
  rw [Nat.le_zero.mp hz] at h
  simp [fraction, profile] at h
  linarith

/-- Every fixed positive proportion strictly below one has the same exact cost exponent. -/
theorem rate (R D : ℕ → ℕ) {p β η : ℝ} (pp : 0<p) (ph : p<1/2) (bp : 0<β)
    (ep : 0<η) (e1 : η<1) (fit : ∀ n, D n≤n)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p))
    (block : Tendsto (fun n => ((n-D n:ℕ):ℝ)/n) atTop (𝓝 β)) :
    Tendsto (fun n => log (minimum n (D n) (R n) η)/n) atTop (𝓝 (β*binEntropy p)) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨q,qp,ltq,gt⟩ := subcritical_test pp ht
    obtain ⟨cost,low,_⟩ := rounded_law R D pp ph qp (ltq.trans ph) bp fit radius block
    filter_upwards [cost.eventually_const_lt gt,(low ltq).eventually_lt_const ep,
      eventually_gt_atTop (0:ℕ)] with n large fail nn
    have smaller : volume (n-D n) (rounded q (n-D n)) ≤ minimum n (D n) (R n) η := by
      by_contra! less
      exact fail.not_ge ((feasible (fit n) (R n) e1.le).trans (fraction_mono _ _ _ less.le))
    exact large.trans_le (div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast volume_pos _ _)
      (by exact_mod_cast smaller)) (Nat.cast_nonneg _))
  · intro t ht
    obtain ⟨q,ltq,qh,lt⟩ := supercritical_test ph ht
    obtain ⟨cost,_,high⟩ := rounded_law R D pp ph (pp.trans ltq) qh bp fit radius block
    filter_upwards [cost.eventually_lt_const lt,(high ltq).eventually_const_lt e1,
      eventually_gt_atTop (0:ℕ)] with n small works nn
    have size : minimum n (D n) (R n) η ≤ volume (n-D n) (rounded q (n-D n)) :=
      Nat.sInf_le (s := {m : ℕ | η≤fraction n (D n) (R n) m}) works.le
    have pos : (0:ℝ) < minimum n (D n) (R n) η := by exact_mod_cast minimum_pos (fit n) (R n) ep e1.le
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log pos (by exact_mod_cast size))
      (Nat.cast_nonneg _)) small

end Green49PartialCoverConfidence

#print axioms Green49PartialCoverConfidence.feasible
#print axioms Green49PartialCoverConfidence.rate
