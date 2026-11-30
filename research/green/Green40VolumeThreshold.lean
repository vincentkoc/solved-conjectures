import Green40LogarithmicMomentLaw

/-! # The first length at which a binary Hamming ball exceeds a prescribed size -/

open Filter Topology Asymptotics Green40 Green40BallVolumeGrowth Green40HarmonicVolumeMoments
  Green40FillingClassDensities Green40SupportingClassDensities
open scoped Classical

namespace Green40VolumeThreshold

noncomputable def volumeCut (R d : ℕ) (x : ℝ) := sInf {n : ℕ | x*2^d < (vol R n : ℝ)}

theorem cut_exceeds {R : ℕ} (hr : 0 < R) (d : ℕ) (x : ℝ) :
    x*2^d < (vol R (volumeCut R d x) : ℝ) := by
  apply Nat.sInf_mem (s:={n : ℕ | x*2^d < (vol R n : ℝ)})
  have up : Tendsto (fun n => (vol R n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (vol_unbounded hr)
  exact (up.eventually_gt_atTop (x*2^d)).exists

theorem before_cut_iff {R : ℕ} (hr : 0 < R) (d n : ℕ) (x : ℝ) :
    n < volumeCut R d x ↔ (vol R n : ℝ) ≤ x*2^d := by
  constructor
  · intro hn
    by_contra! h
    exact hn.not_ge (Nat.sInf_le (s:={n : ℕ | x*2^d < (vol R n : ℝ)}) h)
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) ((cut_exceeds hr d x).trans_le (Nat.cast_le.mpr (vol_mono R hn)))

theorem cut_up {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d : ℕ => volumeCut R d x) atTop atTop := by
  have sizes := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_mul_atTop hx
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [sizes.eventually_ge_atTop (vol R n : ℝ)] with d hd
  exact ((before_cut_iff hr d n x).mpr hd).le

theorem cut_rate {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun d : ℕ => (vol R (volumeCut R d x) : ℝ)/2^d) atTop (𝓝 x) := by
  let n := fun d => volumeCut R d x-1
  have up : Tendsto n atTop atTop := pred_tendsto.comp (cut_up hr hx)
  have upper := ((relative_volume R).comp up).mul_const x
  rw [one_mul] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun d => (le_div_iff₀ (by positivity)).mpr (cut_exceeds hr d x).le
  · filter_upwards [(cut_up hr hx).eventually_ge_atTop 1] with d hd
    have pred : n d < volumeCut R d x := by dsimp [n];omega
    have small := (before_cut_iff hr d (n d) x).mp pred
    have add : n d+1=volumeCut R d x := by dsimp [n];omega
    change (vol R (volumeCut R d x) : ℝ)/2^d ≤ ((vol R (n d+1) : ℝ)/vol R (n d))*x
    rw [add]
    have pos : 0 < (vol R (n d) : ℝ) := by exact_mod_cast vol_pos R _
    have a : (vol R (n d) : ℝ)/2^d ≤ x := (div_le_iff₀ (by positivity)).mpr small
    calc _ = ((vol R (volumeCut R d x) : ℝ)/vol R (n d))*((vol R (n d) : ℝ)/2^d) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)

/-- Logarithmic coordinates for the leading ball-volume term at redundancy d. -/
noncomputable def level (R d n : ℕ) : ℝ :=
  R*Real.log n - Real.log R.factorial-d*Real.log 2

theorem level_limit {R : ℕ} {n d : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (up : Tendsto n atTop atTop)
    (lim : Tendsto (fun k => (vol R (n k) : ℝ)/2^(d k)) atTop (𝓝 y)) :
    Tendsto (fun k => level R (d k) (n k)) atTop (𝓝 (Real.log y)) := by
  have nz : ∀ᶠ k : ℕ in atTop, (k : ℝ)^R/R.factorial ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    positivity
  have asymp := ((isEquivalent_iff_tendsto_one nz).mp (volume_equiv R)).comp up
  have g := (lim.div asymp one_ne_zero).log (by simpa using hy.ne')
  rw [div_one] at g
  apply g.congr'
  filter_upwards [up.eventually_ge_atTop 1] with k hk
  have pos : (vol R (n k) : ℝ) ≠ 0 := by exact_mod_cast (vol_pos R _).ne'
  have npos : (n k : ℝ) ≠ 0 := by positivity
  have fac : (R.factorial : ℝ) ≠ 0 := by positivity
  change Real.log (((vol R (n k) : ℝ)/2^(d k))/((vol R (n k) : ℝ)/((n k : ℝ)^R/R.factorial))) = _
  have eq : ((vol R (n k) : ℝ)/2^(d k))/((vol R (n k) : ℝ)/((n k : ℝ)^R/R.factorial)) =
      ((n k : ℝ)^R/R.factorial)/2^(d k) := by field_simp
  rw [eq,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) fac,
    Real.log_pow,Real.log_pow]
  rfl

#print axioms before_cut_iff
#print axioms cut_rate
#print axioms level_limit
end Green40VolumeThreshold
