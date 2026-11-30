import Green51RankCutoffCalibration
import Green51CriticalBernoulliMarks

/-! # Calibrating every position in the affine-flat transition -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology

theorem schedule_exists {r : ℕ} (hr : 0< r) (x : ℝ) : ∃ p : ℕ → Set.Icc (0:ℝ) 1,
    ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=flatTarget r n+x*sqrt (flatTarget r n) := by
  let L (n : ℕ) := flatTarget r n+x*sqrt (flatTarget r n)
  have center : Tendsto (fun n => (L n-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    apply Eventually.of_forall
    intro n
    simp [L,(sqrt_pos.mpr (target_pos hr n)).ne']
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 0
  have cap := linear_cap hr center
  have smaller : Tendsto (fun n : ℕ => (2*slope r)*dimension n/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [dimension,mul_div_assoc] using (shifted_polynomial_decay 1).const_mul (2*slope r)
  have ok : ∀ᶠ n : ℕ in atTop,0≤ L n ∧ L n≤(sites n).card := by
    filter_upwards [live,cap,smaller.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n h l e
    have size : 2^n≤(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
    exact ⟨h,l.trans (((div_lt_one (by positivity)).mp e).le.trans (by exact_mod_cast size))⟩
  have pick (n : ℕ) : ∃ a : Set.Icc (0:ℝ) 1,(0≤ L n ∧ L n≤(sites n).card) → hole_mean n a=L n := by
    by_cases h : 0≤ L n ∧ L n≤(sites n).card
    · obtain ⟨a,ha,eq⟩ := attain_mean n h.1 h.2
      exact ⟨⟨a,ha⟩,fun _ => eq⟩
    · exact ⟨⟨0,by constructor <;> norm_num⟩,fun no => (h no).elim⟩
  choose p hit using pick
  exact ⟨p,ok.mono fun n h => hit n h⟩

theorem rank_two_slope : slope 2=2*log 2/log (4/3) := by
  have c : clear 2=(4/3:ℝ)⁻¹ := by norm_num [clear]
  simp only [slope,c,Real.log_inv,neg_neg,Nat.cast_ofNat]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.schedule_exists
#print axioms Green51FixedCodimensionFlats.rank_two_slope
