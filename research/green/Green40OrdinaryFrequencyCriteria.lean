import Green40OrdinaryDensityDichotomy

/-! # Exact criterion for the existence of an ordinary threshold frequency -/

open Filter Finset Topology Green40 Green40ResidueLengthLimits Green40LogarithmicScale
  Green40DensityCutIntervals Green40LogarithmicCutLaw Green40HarmonicDensityDistribution
  Green40NaturalPeriodCounts Green40OrdinaryDensityDichotomy
open scoped Classical

namespace Green40OrdinaryFrequencyCriteria

private theorem count_not (P : ℕ → Prop) (N : ℕ) : count (fun n => ¬P n) N = N-count P N := by
  have eq : count (fun n => ¬P n) N+count P N = N := by
    unfold count
    rw [←Finset.sum_add_distrib]
    calc _ = ∑ _ ∈ range N, (1:ℝ) := by
           apply Finset.sum_congr rfl
           intro n _
           by_cases h : P n <;> simp [h]
         _ = N := by simp
  linarith

private theorem weight_not (P : ℕ → Prop) (N : ℕ) : weight (fun n => ¬P n) N = Real.log N-weight P N := by
  have eq : weight (fun n => ¬P n) N+weight P N = Real.log N := by
    unfold weight
    rw [←Finset.sum_add_distrib]
    calc _ = ∑ n ∈ range N, logWeight n := by
           apply Finset.sum_congr rfl
           intro n _
           by_cases h : P n <;> simp [h]
         _ = Real.log N := by simp only [logWeight,Finset.sum_range_sub (fun n : ℕ => Real.log n),Nat.cast_zero,Real.log_zero,sub_zero]
  linarith

theorem weighted_increment {R : ℕ} (hr : 0 < R) (x : ℝ) :
    Tendsto (fun k => weight (below R x) (start R (k+1))-weight (below R x) (start R k)) atTop
      (𝓝 (distribution R x*Real.log 2)) := by
  by_cases hx : 0<x
  · have lim := period_increment hr hx
    have eq : distribution R x*Real.log 2 = (∑ j : Fin R, Green40LogarithmicCutLaw.slice
        (Green40SupportingClassDensities.classDensity R j.val) x)/R := by
      rw [distribution,if_pos hx]
      have L := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
      field_simp
    rw [eq];exact lim
  · have h (N : ℕ) : weight (below R x) N=0 := by
      apply Finset.sum_eq_zero
      intro n _
      apply if_neg
      change ¬(minDensity n R).toReal ≤ x
      have := true_density_ge_one R n
      linarith
    simp only [h,sub_self,distribution,if_neg hx,zero_mul]
    exact tendsto_const_nhds

theorem zero_iff {R : ℕ} (hr : 0 < R) (x : ℝ) :
    Tendsto (fun N : ℕ => count (below R x) N/N) atTop (𝓝 0) ↔ distribution R x = 0 := by
  have lim := weighted_increment hr x
  constructor
  · intro h
    have eq := tendsto_nhds_unique lim (window_of_zero_count hr _ h)
    exact (mul_eq_zero.mp eq).resolve_right (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  · intro eq
    apply zero_count_of_window hr
    simpa only [eq,zero_mul] using lim

private theorem log_increment {R : ℕ} (hr : 0 < R) :
    Tendsto (fun k => Real.log (start R (k+1))-Real.log (start R k)) atTop (𝓝 (Real.log 2)) := by
  have lim := (next_scale hr).div (start_scale hr) (coefficient_pos hr 0).ne'
  rw [mul_div_cancel_left₀ _ (coefficient_pos hr 0).ne'] at lim
  apply (lim.log (by norm_num)).congr'
  filter_upwards [(start_up hr).eventually_ge_atTop 1,((start_up hr).comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 1] with k ha hb
  have a : (start R k : ℝ) ≠ 0 := by positivity
  have b : (start R (k+1) : ℝ) ≠ 0 := by exact_mod_cast (show start R (k+1) ≠ 0 by exact Nat.ne_of_gt hb)
  change Real.log (((start R (k+1) : ℝ)/2^k)/((start R k : ℝ)/2^k)) = _
  rw [div_div_div_cancel_right₀ (by positivity),Real.log_div b a]

private theorem complement_count {P : ℕ → Prop} {p : ℝ}
    (h : Tendsto (fun N : ℕ => count P N/N) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => count (fun n => ¬P n) N/N) atTop (𝓝 (1-p)) := by
  apply (h.const_sub 1).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [count_not,sub_div,div_self (by positivity : (N:ℝ) ≠ 0)]

theorem one_iff {R : ℕ} (hr : 0 < R) (x : ℝ) :
    Tendsto (fun N : ℕ => count (below R x) N/N) atTop (𝓝 1) ↔ distribution R x = 1 := by
  let P := below R x
  have lim : Tendsto (fun k => weight (fun n => ¬P n) (start R (k+1))-weight (fun n => ¬P n) (start R k)) atTop
      (𝓝 (Real.log 2-distribution R x*Real.log 2)) := by
    apply ((log_increment hr).sub (weighted_increment hr x)).congr
    intro k
    rw [weight_not,weight_not]
    dsimp [P]
    ring
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · intro h
    have hz := complement_count h
    rw [sub_self] at hz
    have eq := tendsto_nhds_unique lim (window_of_zero_count hr _ hz)
    exact (mul_left_inj' lp.ne').mp (show distribution R x*Real.log 2 = 1*Real.log 2 by linarith)
  · intro eq
    rw [eq,one_mul,sub_self] at lim
    have hz := complement_count (zero_count_of_window hr _ lim)
    simpa only [not_not,sub_zero] using hz

theorem converges_iff {R : ℕ} (hr : 0 < R) (x p : ℝ) :
    Tendsto (fun N : ℕ => count (below R x) N/N) atTop (𝓝 p) ↔
      (p=0 ∧ distribution R x=0) ∨ (p=1 ∧ distribution R x=1) := by
  constructor
  · intro h
    rcases zero_or_one hr x p h with rfl|rfl
    · exact Or.inl ⟨rfl,(zero_iff hr x).mp h⟩
    · exact Or.inr ⟨rfl,(one_iff hr x).mp h⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact (zero_iff hr x).mpr h
    · exact (one_iff hr x).mpr h

#print axioms weighted_increment
#print axioms zero_iff
#print axioms one_iff
#print axioms converges_iff
end Green40OrdinaryFrequencyCriteria
