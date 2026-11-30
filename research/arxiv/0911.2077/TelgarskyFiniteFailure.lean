import FormalConjectures.Arxiv.«0911.2077».Conjecture6_3
import TelgarskyEntropyEstimates

/-! A finite upper-half failure criterion from a single binomial atom and a Gaussian tail bound. -/

open NNReal ProbabilityTheory MeasureTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

theorem neighbor_coefficient (n : ℕ) :
    4 ^ (n + 1) ≤ 2 * (2 * (n + 1) + 1) * (2 * (n + 1)).choose n := by
  have he := Nat.choose_succ_right_eq (2 * (n + 1)) n
  rw [show 2 * (n + 1) - n = n + 2 by omega] at he
  have hmid : (2 * (n + 1)).choose (n + 1) ≤ 2 * (2 * (n + 1)).choose n := by
    by_contra! hlt
    have hh := Nat.mul_lt_mul_of_pos_right hlt (Nat.succ_pos n)
    rw [he] at hh
    nlinarith [Nat.zero_le ((2 * (n + 1)).choose n * n)]
  calc
    _ ≤ _ := Nat.four_pow_le_two_mul_add_one_mul_central_binom (n + 1)
    _ ≤ (2 * (n + 1) + 1) * (2 * (2 * (n + 1)).choose n) :=
      Nat.mul_le_mul_left _ hmid
    _ = _ := by ring

/-- A uniform lower bound for the missing mass in the original inclusive upper tail. -/
theorem missing_mass (k : ℕ) (hk : 0 < k) (p : unitInterval) :
    (4 * (p : ℝ) * (1 - p)) ^ (k + 1) ≤
      8 * (2 * (k : ℝ) + 1) *
        (1 - (binomial (2 * k) p).real (Set.Icc k (2 * k))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let μ := binomial (2 * (n + 1)) p
  have hsub : ({n} : Set ℕ) ⊆ (Set.Icc (n + 1) (2 * (n + 1)))ᶜ := by
    intro j hj
    simp only [Set.mem_singleton_iff] at hj
    subst j
    simp
  have hbound := measureReal_mono (μ := μ) hsub
  rw [probReal_compl_eq_one_sub (by measurability)] at hbound
  change (binomial (2 * (n + 1)) p).real {n} ≤ _ at hbound
  rw [binomial_real_singleton, show 2 * (n + 1) - n = n + 2 by omega] at hbound
  have hc : (4 : ℝ) ^ (n + 1) ≤ 2 * (2 * ((n : ℝ) + 1) + 1) *
      ((2 * (n + 1)).choose n : ℝ) := by exact_mod_cast neighbor_coefficient n
  have hp : (p : ℝ) ^ 2 ≤ 1 := by nlinarith [mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2), p.2.2]
  have hpow : 0 ≤ (p : ℝ) ^ n * (1 - p : ℝ) ^ (n + 2) :=
    mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  push_cast
  calc
    _ = 4 * 4 ^ (n + 1) * (p : ℝ) ^ 2 * ((p : ℝ) ^ n * (1 - p : ℝ) ^ (n + 2)) := by
      simp only [Nat.succ_eq_add_one, mul_pow, pow_succ]; ring
    _ ≤ 4 * (2 * (2 * ((n : ℝ) + 1) + 1) * ((2 * (n + 1)).choose n : ℝ)) * 1 *
        ((p : ℝ) ^ n * (1 - p : ℝ) ^ (n + 2)) := by gcongr
    _ = 8 * (2 * ((n : ℝ) + 1) + 1) *
        (((2 * (n + 1)).choose n : ℝ) * (p : ℝ) ^ n * (1 - p : ℝ) ^ (n + 2)) := by ring
    _ ≤ _ := by gcongr

theorem gaussian_lower_tail {z : ℝ} (hz : z ≤ 0) :
    cdf (gaussianReal 0 1) z ≤ Real.exp (-(z ^ 2) / 2) := by
  rw [cdf_eq_real]
  have h := measure_le_le_exp_mul_mgf (X := id) z hz
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) z)
  rw [mgf_id_gaussianReal, ← Real.exp_add] at h
  apply h.trans_eq
  congr 1
  norm_num
  ring

/-- Strict failure outside a shrinking window, with the same CDF and inclusive binomial event
as in the source declaration. The parameter here lies above one half. -/
theorem slud_failure (k : ℕ) (hk : 0 < k) (p : unitInterval)
    (hp : 1 / 2 < (p : ℝ)) (hp' : (p : ℝ) < 1)
    (h : 1 + Real.log (8 * (2 * (k : ℝ) + 1)) < 8 * ((k : ℝ) - 1) * ((p : ℝ) - 1 / 2) ^ 4) :
    (binomial (2 * k) p).real (Set.Icc k (2 * k)) <
      1 - cdf (gaussianReal 0 1)
        ((1 / 2 - (p : ℝ)) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ)))) := by
  let a := 4 * ((p : ℝ) - 1 / 2) ^ 2
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hv : 0 < (p : ℝ) * (1 - p) := mul_pos hp₀ (sub_pos.mpr hp')
  have hid : 1 - a = 4 * (p : ℝ) * (1 - p) := by dsimp [a]; ring
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a < 1 := by nlinarith only [hid,hv]
  have hc := gaussian_lt_atom_scale ha ha' k hk (by dsimp [a]; linarith only [h])
  let z := (1 / 2 - (p : ℝ)) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ)))
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (Real.sqrt_nonneg _)
  have hs : (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) ^ 2 = 2 * (k : ℝ) := by
    exact_mod_cast NNReal.sq_sqrt (2 * (k : ℝ≥0))
  have he : -(z ^ 2) / 2 = -(k : ℝ) * a / (1 - a) := by
    dsimp [z]
    rw [div_pow, mul_pow, hs, Real.sq_sqrt hv.le, hid]
    dsimp [a]
    field_simp
    ring
  have hg := gaussian_lower_tail hz
  rw [he] at hg
  have hb := missing_mass k hk p
  rw [← hid] at hb
  have hpos : 0 < 8 * (2 * (k : ℝ) + 1) := by positivity
  have hlt := lt_of_lt_of_le hc hb
  have hm := lt_of_mul_lt_mul_left hlt hpos.le
  change _ < 1 - cdf _ z
  linarith

/-- Uniform form of Telgarsky's shrinking-endpoint observation for even sample sizes. -/
theorem eventually_slud_failure {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ p : unitInterval, 1 / 2 + ε ≤ (p : ℝ) → (p : ℝ) < 1 →
      (binomial (2 * k) p).real (Set.Icc k (2 * k)) <
        1 - cdf (gaussianReal 0 1)
          ((1 / 2 - (p : ℝ)) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ)))) := by
  have ht : Tendsto (fun k : ℕ => 8 * (2 * (k : ℝ) + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop m]
      with k hk
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 0 < ε ^ 4 := by positivity
  have hl := ht.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < ε ^ 4 / 8 by positivity))
  filter_upwards [hl, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ε ^ 4 + 4),
    eventually_ge_atTop (1 : ℕ)] with k hlog hk hk' p hp hp'
  have hx : 1 ≤ 8 * (2 * (k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  change ‖Real.log (8 * (2 * (k : ℝ) + 1))‖ ≤ ε ^ 4 / 8 * ‖8 * (2 * (k : ℝ) + 1)‖ at hlog
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx), Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at hlog
  have hmul := mul_le_mul_of_nonneg_right hk he.le
  have hcancel : (1 / ε ^ 4 + 4) * ε ^ 4 = 1 + 4 * ε ^ 4 := by field_simp
  rw [hcancel] at hmul
  apply slud_failure k hk' p (by linarith) hp'
  have hδ : ε ^ 4 ≤ ((p : ℝ) - 1 / 2) ^ 4 := pow_le_pow_left₀ hε.le (by linarith) _
  have hk'' : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
  have hscale := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 8 * ((k : ℝ) - 1) by linarith)
  linarith only [hlog,hmul,hscale,he]

#print axioms Arxiv.«0911.2077».UpperHalf.neighbor_coefficient
#print axioms Arxiv.«0911.2077».UpperHalf.missing_mass
#print axioms Arxiv.«0911.2077».UpperHalf.gaussian_lower_tail
#print axioms Arxiv.«0911.2077».UpperHalf.slud_failure
#print axioms Arxiv.«0911.2077».UpperHalf.eventually_slud_failure

end Arxiv.«0911.2077».UpperHalf
