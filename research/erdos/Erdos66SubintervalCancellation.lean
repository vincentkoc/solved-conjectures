import Erdos66UniformFrequencyCutoffs

/-! Every subinterval of [0,N] has a small twisted sum, uniformly for
frequencies whose distance from one is large on the scale 1/N. -/

open Filter Real Finset AdditiveCombinatorics Erdos66IntervalMomentInversion
  Erdos66UniformDiscLaw Erdos66HardCutoffProfile Erdos66AbelSquareIdentity
open scoped Topology

namespace Erdos66SubintervalCancellation

theorem norm_hard_le_count (A : Set ℕ) (m : ℕ) {w : ℂ} (unit : ‖w‖ = 1) :
    ‖hard A m w‖ ≤ count A m := by
  classical
  apply (norm_sum_le _ _).trans_eq
  simp only [term, apply_ite norm, norm_pow, unit, one_pow, norm_zero]
  rw [← sum_filter]
  simp [count]

theorem scale_le {m N : ℕ} (hm : m ≤ N) {a : ℝ} (ha : 0 ≤ a)
    (small : (m : ℝ) ≤ a^2 * N) : sqrt (scale m) ≤ a * sqrt (scale N) := by
  by_cases z : m = 0
  · simpa only [z, scale, Nat.cast_zero, zero_mul, sqrt_zero] using mul_nonneg ha (sqrt_nonneg (scale N))
  have logle : log (m : ℝ) ≤ log N := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero z)
    (by exact_mod_cast hm)
  have ln : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have e : scale m ≤ a^2 * scale N := by
    unfold scale
    calc
      (m : ℝ) * log m ≤ m * log N := mul_le_mul_of_nonneg_left logle (by positivity)
      _ ≤ (a^2 * N) * log N := mul_le_mul_of_nonneg_right small ln
      _ = _ := by ring
  simpa [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha] using Real.sqrt_le_sqrt e

theorem root_atTop : Tendsto (fun N : ℕ => sqrt (scale N)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)] with N h
  exact sqrt_le_sqrt (by simpa [scale] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N))

theorem prefix_bound {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ w : ℂ, ‖w‖ = 1 → (B : ℝ) ≤ N * ‖1-w‖ →
      ∀ m ≤ N, ‖hard A m w‖ ≤ ε * sqrt (scale N) := by
  let C := Erdos66PolynomialSpectralTests.factor c + 1
  have cp : 0 < C := by dsimp [C, Erdos66PolynomialSpectralTests.factor]; positivity
  let a := ε / C
  have ap : 0 < a := div_pos ep cp
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((counting law).eventually_lt_const
    (show Erdos66PolynomialSpectralTests.factor c < C by dsimp [C]; linarith))
  obtain ⟨J, hJ⟩ := Erdos66UniformFrequencyCutoffs.uniform law ep
  obtain ⟨T, hT⟩ := eventually_atTop.mp (root_atTop.eventually_ge_atTop (((K+2:ℕ):ℝ) / ε))
  obtain ⟨B, hB⟩ := exists_nat_ge ((max J 2 : ℕ) / a^2 : ℝ)
  refine ⟨max T B, fun N hN w unit sep m hm => ?_⟩
  have tiny : ((K+2:ℕ):ℝ) ≤ ε * sqrt (scale N) := by
    have h := hT N ((le_max_left _ _).trans hN)
    exact (div_le_iff₀ ep).mp h |>.trans_eq (mul_comm _ _)
  by_cases hsmall : m < max K 2
  · have e : count A m ≤ m+1 := by
      classical
      exact (card_filter_le _ _).trans_eq (card_range _)
    have bound : count A m ≤ K+2 := by omega
    exact (norm_hard_le_count A m unit).trans ((by exact_mod_cast bound : (count A m:ℝ) ≤ (K+2:ℕ)).trans tiny)
  have mpos : 0 < scale m := mul_pos (by exact_mod_cast (by omega : 0 < m))
    (log_pos (by exact_mod_cast (by omega : 1 < m)))
  have rm := sqrt_pos.mpr mpos
  by_cases small : (m : ℝ) ≤ a^2 * N
  · have bound := (div_lt_iff₀ rm).mp (hK m (by omega))
    have sc := scale_le hm ap.le small
    have ca : C*a = ε := by dsimp [a];field_simp
    calc
      ‖hard A m w‖ ≤ count A m := norm_hard_le_count A m unit
      _ ≤ C * sqrt (scale m) := bound.le
      _ ≤ C * (a * sqrt (scale N)) := mul_le_mul_of_nonneg_left sc cp.le
      _ = _ := by rw [←mul_assoc, ca]
  have cap : ((max J 2 : ℕ):ℝ) ≤ (max T B : ℕ) * a^2 := by
    exact (div_le_iff₀ (sq_pos_of_pos ap)).mp
      (hB.trans (by exact_mod_cast le_max_right T B))
  have jb : (J : ℝ) ≤ (max T B : ℕ) * a^2 :=
    (by exact_mod_cast le_max_left J 2 : (J:ℝ) ≤ (max J 2:ℕ)).trans cap
  have large : a^2 * N ≤ (m:ℝ) := le_of_lt (lt_of_not_ge small)
  have jm : J ≤ m := by
    have hN' : ((max T B : ℕ):ℝ) ≤ N := by exact_mod_cast hN
    exact_mod_cast (jb.trans ((mul_le_mul_of_nonneg_right hN' (sq_nonneg a)).trans
      ((mul_comm (N:ℝ) _).le.trans large)))
  have ms : (J:ℝ) ≤ m * ‖1-w‖ := calc
    (J:ℝ) ≤ (max T B : ℕ) * a^2 := jb
    _ ≤ (N * ‖1-w‖) * a^2 := mul_le_mul_of_nonneg_right sep (sq_nonneg a)
    _ = (a^2 * N) * ‖1-w‖ := by ring
    _ ≤ (m:ℝ) * ‖1-w‖ := mul_le_mul_of_nonneg_right large (norm_nonneg _)
  have bound := hJ m jm w unit ms
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rm, div_lt_iff₀ rm] at bound
  have sc := scale_le hm (a:=1) (by norm_num) (by simpa using (show (m:ℝ) ≤ N by exact_mod_cast hm))
  simpa using bound.le.trans (mul_le_mul_of_nonneg_left sc ep.le)

theorem intervals {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ w : ℂ, ‖w‖ = 1 → (B : ℝ) ≤ N * ‖1-w‖ →
      ∀ a b : ℕ, a ≤ b → b ≤ N →
        ‖∑ n ∈ Ioc a b, term A w n‖ ≤ ε * sqrt (scale N) := by
  obtain ⟨B, est⟩ := prefix_bound law (half_pos ep)
  refine ⟨B, fun N hN w unit sep a b ab bN => ?_⟩
  have eqn : ∑ n ∈ Ioc a b, term A w n = hard A b w - hard A a w := by
    rw [← Ico_succ_succ_eq_Ioc]
    exact sum_Ico_eq_sub (term A w) (Nat.succ_le_succ ab)
  rw [eqn]
  have e := est N hN w unit sep
  calc
    ‖hard A b w - hard A a w‖ ≤ ‖hard A b w‖ + ‖hard A a w‖ := norm_sub_le _ _
    _ ≤ ε/2 * sqrt (scale N) + ε/2 * sqrt (scale N) := add_le_add (e b bN) (e a (ab.trans bN))
    _ = _ := by ring

end Erdos66SubintervalCancellation
