import ThetaPrefixNeutralBranch

/-! Transport of the missed mass into shrinking intervals at the neutral endpoint. -/
noncomputable section
open Set Finset Filter MeasureTheory Topology
namespace Arxiv.«2501.03234».ThetaPrefixShrinkingIntervals
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch

def start (s : ℕ) : ℝ := 1-((s : ℝ)+1)⁻¹
def tailIntegral (s : ℕ) (f : ℝ → ℝ) : ℝ := ∫ x in start s..1, f x

theorem start_mem (s : ℕ) : start s ∈ Icc (0 : ℝ) 1 := by
  have hs : 1 ≤ (s : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  unfold start
  exact ⟨sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr hs),sub_le_self _ (by positivity)⟩

lemma integrable {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) (s : ℕ) :
    IntervalIntegrable f volume (start s) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (start_mem s).2]
  exact h.mono (Icc_subset_Icc_left (start_mem s).1)

private lemma next (s : ℕ) : (2 - start s)⁻¹ = start (s+1) := by
  unfold start
  push_cast
  have h : 0 ≤ (s : ℝ) := s.cast_nonneg
  have he : 2 - (1 - ((s : ℝ)+1)⁻¹) = ((s : ℝ)+1+1)/((s : ℝ)+1) := by
    field_simp
    ring
  rw [he,inv_div]
  field_simp
  ring

theorem move (s : ℕ) (f : ℝ → ℝ) : tailIntegral s (left f 0) = tailIntegral (s+1) f := by
  let g (x : ℝ) := (2-x)⁻¹
  have hder {x : ℝ} (h : x ≤ 1) : HasDerivAt g (((2-x)⁻¹)^2) x := by
    have hden : 2-x ≠ 0 := by linarith
    have d := ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).inv hden
    simpa only [g,zero_sub,neg_neg,one_div,inv_pow] using! d
  have hcont : ContinuousOn g (uIcc (start s) 1) := by
    rw [uIcc_of_le (start_mem s).2]
    exact fun x hx => (hder hx.2).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo (min (start s) 1) (max (start s) 1),
      HasDerivAt g (((2-x)⁻¹)^2) x := by
    rw [max_eq_right (start_mem s).2]
    exact fun _ hx => hder hx.2.le
  have e := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := f) hcont hd
    (fun _ _ => sq_nonneg _)
  norm_num [tailIntegral,left,weight,g,Function.comp_def,next] at e ⊢
  exact e

lemma mass_step (s n : ℕ) :
    tailIntegral s (density (n+1)) + tailIntegral s (errorTerm n) =
      tailIntegral (s+1) (density n) := by
  rw [← move]
  unfold tailIntegral
  rw [← intervalIntegral.integral_add (integrable (density_cont _) _)
    (integrable (error_cont _) _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [errorTerm]
  ring

theorem transport (n s : ℕ) :
    tailIntegral s (density n) + ∑ k ∈ range n, tailIntegral (s+n-1-k) (errorTerm k) =
      ((s+n : ℕ)+1 : ℝ)⁻¹ := by
  induction n generalizing s with
  | zero => simp [tailIntegral,start,density]
  | succ n ih =>
    have h := ih (s+1)
    have hm := mass_step s n
    rw [sum_range_succ]
    have hs : s+(n+1)-1-n = s := by omega
    rw [hs]
    have hi : s+(n+1) = s+1+n := by omega
    rw [hi]
    linarith

theorem error_mass (s k : ℕ) :
    0 ≤ tailIntegral s (errorTerm k) ∧
      tailIntegral s (errorTerm k) ≤ ((s : ℝ)+1)⁻¹ * (((k : ℝ)+2)⁻¹)^2 := by
  have mem : ∀ x ∈ Icc (start s) 1, x ∈ Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨(start_mem s).1.trans hx.1,hx.2⟩
  refine ⟨intervalIntegral.integral_nonneg (start_mem s).2 (fun x hx => (error_bounds k (mem x hx)).1),?_⟩
  have he := intervalIntegral.integral_mono_on (μ := volume) (start_mem s).2
    (integrable (error_cont k) s) (intervalIntegrable_const (c := (((k : ℝ)+2)⁻¹)^2))
    (fun x hx => (error_bounds k (mem x hx)).2)
  simpa [tailIntegral,start] using he

theorem boundary_limit (k : ℕ) :
    Tendsto (fun s : ℕ => ((s : ℝ)+1)*tailIntegral s (errorTerm k)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hc := (error_cont k) (x := 1) (by norm_num)
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  have hlim : Tendsto (fun s : ℕ => ((s : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hδ)
  refine ⟨N,fun s hs => ?_⟩
  have small (x : ℝ) (hx : x ∈ Icc (start s) 1) : errorTerm k x ≤ ε/2 := by
    have hu : x ∈ Icc (0 : ℝ) 1 := ⟨(start_mem s).1.trans hx.1,hx.2⟩
    have hd : dist x 1 < δ := by
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)]
      have hl := hx.1
      unfold start at hl
      linarith [hN s hs]
    have hh := hclose hu hd
    rw [error_endpoint, Real.dist_eq,sub_zero,abs_of_nonneg (error_bounds k hu).1] at hh
    exact hh.le
  have hi := intervalIntegral.integral_mono_on (μ := volume) (start_mem s).2
    (integrable (error_cont k) s) (intervalIntegrable_const (c := ε/2)) small
  have hi' : tailIntegral s (errorTerm k) ≤ ((s : ℝ)+1)⁻¹ * (ε/2) := by
    simpa [tailIntegral,start,mul_div_assoc] using hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (by positivity) (error_mass s k).1)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi' (by positivity))
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  linarith

#print axioms boundary_limit

#print axioms move
#print axioms transport
#print axioms error_mass

end Arxiv.«2501.03234».ThetaPrefixShrinkingIntervals
