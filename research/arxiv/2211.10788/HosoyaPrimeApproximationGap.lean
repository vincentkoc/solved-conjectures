import HosoyaPrimeNearestNumerators

/-! A gap between the extremal and all other prime-denominator approximations. -/
namespace Arxiv.«2211.10788».PrimeApproximation
open Real Filter
open scoped Topology

noncomputable def remainderBound (p : ℕ) : ℝ := 11*(3/(p:ℝ))^2
noncomputable def normalized (b : Bool) (p : ℕ) : ℝ := sqrt 5*score b p

theorem remainder_nonneg (p : ℕ) : 0≤remainderBound p := by unfold remainderBound;positivity

theorem remainder_tends_zero : Tendsto remainderBound atTop (𝓝 0) := by
  have inv : Tendsto (fun p : ℕ=>1/(p:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t:=((inv.const_mul 3).pow 2).const_mul 11
  change Tendsto (fun p : ℕ=>11*(3/(p:ℝ))^2) atTop (𝓝 0)
  simpa [div_eq_mul_inv] using t

theorem small_error (b : Bool) {p : ℕ} (hp : 0<p) (h : score b p≤3) :
    |(|(form p (closest b p):ℝ)|)-normalized b p|≤remainderBound p := by
  apply (score_accuracy b hp).trans
  unfold remainderBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (div_nonneg (score_nonneg ..) (by positivity))
  exact div_le_div_of_nonneg_right h (by positivity)

theorem error_of_hit (b : Bool) {p : ℕ} (hp : 6≤p) (hit : diagonal b p) :
    |normalized b p-1|≤remainderBound p := by
  have e:=small_error b (by omega : 0<p) ((score_of_diagonal b hp hit).trans (by norm_num))
  have eq : |(form p (closest b p):ℝ)|=1 := by exact_mod_cast (diagonal_iff_unit b hp).mp hit
  rwa [eq,abs_sub_comm] at e

theorem gap_of_miss (b : Bool) {p : ℕ} (hp : p.Prime) (large : 6≤p) (miss : ¬diagonal b p) :
    5-remainderBound p≤normalized b p := by
  by_cases small : score b p≤3
  · have g:=(norm_gap (hp.odd_of_ne_two (by omega)) (closest b p)).resolve_left
        (fun e=>miss ((diagonal_iff_unit b large).mpr e))
    have g' : 5≤|(form p (closest b p):ℝ)| := by exact_mod_cast g
    linarith only [g',le_of_abs_le (small_error b (by omega : 0<p) small)]
  · unfold normalized
    have m:=mul_le_mul_of_nonneg_right sqrt_five_bounds.1.le (score_nonneg b p)
    linarith [remainder_nonneg p]

theorem universal_bound (b : Bool) {p : ℕ} (hp : p.Prime) (large : 6≤p) :
    1-remainderBound p≤normalized b p := by
  by_cases hit : diagonal b p
  · have e:=(abs_le.mp (error_of_hit b large hit)).1
    linarith
  · linarith [gap_of_miss b hp large hit]

#print axioms gap_of_miss
end Arxiv.«2211.10788».PrimeApproximation
