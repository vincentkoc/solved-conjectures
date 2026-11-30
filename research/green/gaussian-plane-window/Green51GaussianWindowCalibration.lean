import Green51CriticalBernoulliMarks

/-! # Real-valued calibration throughout the square-root window -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Green51GrowingOmissionLaw
open scoped Topology

noncomputable def target (x : ℝ) (n : ℕ) := dimension n+x*Real.sqrt (dimension n)

theorem target_center (x : ℝ) :
    Tendsto (fun n => (target x n-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.of_forall
  intro n
  have pos : 0 < dimension n := by unfold dimension;positivity
  simp [target,(Real.sqrt_pos.mpr pos).ne']

theorem target_feasible (x : ℝ) :
    ∀ᶠ n : ℕ in atTop,0≤ target x n ∧ target x n≤(sites n).card := by
  have small := (shifted_polynomial_decay 1).const_mul (2:ℝ)
  have bound : Tendsto (fun n : ℕ => 2*dimension n/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [mul_div_assoc,dimension] using small
  filter_upwards [(mean_grows (target_center x)).eventually_ge_atTop 0,
    (relative_mean (target_center x)).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    bound.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n lo cap b
  refine ⟨lo,?_⟩
  have first := ((div_lt_iff₀ (by unfold dimension;positivity)).mp cap).le
  have second := ((div_lt_one (by positivity)).mp b).le
  have third : 2^n≤(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
  exact first.trans (second.trans (by exact_mod_cast third))

theorem calibrated_parameters (x : ℝ) :
    ∃ p : ℕ → Set.Icc (0:ℝ) 1,∀ᶠ n : ℕ in atTop,hole_mean n (p n)=target x n := by
  have choose_at (n : ℕ) : ∃ v : Set.Icc (0:ℝ) 1,
      (0≤ target x n ∧ target x n≤(sites n).card) → hole_mean n v=target x n := by
    by_cases h : 0≤ target x n ∧ target x n≤(sites n).card
    · obtain ⟨v,hv,eq⟩ := attain_mean n h.1 h.2
      exact ⟨⟨v,hv⟩,fun _ => eq⟩
    · exact ⟨⟨0,by constructor <;> norm_num⟩,fun hh => (h hh).elim⟩
  choose p hit using choose_at
  exact ⟨p,(target_feasible x).mono fun n h => hit n h⟩

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.target_center
#print axioms Green51GaussianPlaneWindow.target_feasible
#print axioms Green51GaussianPlaneWindow.calibrated_parameters
