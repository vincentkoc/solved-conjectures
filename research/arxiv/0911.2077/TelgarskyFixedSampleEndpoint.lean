import TelgarskyPermissibleBias

/-! For each fixed even sample size the uncorrected Slud bound fails sufficiently close
to the upper endpoint. -/

set_option pp.fullNames true

open ProbabilityTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

theorem endpoint_failure_each (k : ℕ) (hk : 0 < k) :
    ∀ᶠ p : ℝ in 𝓝[<] 1, 0 < tailGap k p := by
  let C := Real.exp (k : ℝ) * ((k+2).factorial : ℝ) / (k : ℝ)^(k+2)
  let H := 8*(2*(k : ℝ)+1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hc : ContinuousAt (fun p : ℝ => 4*p*(1-p)) 1 := by fun_prop
  have hn : ∀ᶠ p : ℝ in 𝓝[<] 1, 4*p*(1-p) < 1/(C*H) := by
    have h : 4*(1:ℝ)*(1-1) < 1/(C*H) := by simp only [sub_self,mul_zero]; positivity
    exact (hc.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num),hn] with p hp hu
  have hp₀ : 0 < p := by linarith [hp.1]
  let u := 4*p*(1-p)
  have hU : 0 < u := by dsimp [u]; positivity [sub_pos.mpr hp.2]
  let q : unitInterval := ⟨p,⟨hp₀.le,hp.2.le⟩⟩
  have hm := missing_mass k hk q
  change u^(k+1) ≤ H * (1 - (binomial (2*k) q).real (Set.Icc k (2*k))) at hm
  have hF : u^(k+1)/H ≤ binomialPrefix (2*k) k p := by
    apply (div_le_iff₀ hH).mpr
    rw [show p=(q:ℝ) by rfl,prefix_eq_missing,mul_comm]
    exact hm
  have hz : score k p ≤ 0 := by
    unfold score
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [hp.1]) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hs : -(score k p)^2 / 2 = (k : ℝ) - (k : ℝ)/u := by
    rw [score_square k hp₀ hp.2,show 1 - 4*(p-1/2)^2 = u by dsimp [u]; ring,
      show 4*(p-1/2)^2 = 1-u by dsimp [u];ring]
    field_simp
    ring
  have hG := gaussian_lower_tail hz
  rw [hs,Real.exp_sub] at hG
  have hpoly := Real.pow_div_factorial_le_exp ((k : ℝ)/u) (show 0 ≤ (k : ℝ)/u by positivity) (k+2)
  have hb : Real.exp (k : ℝ) / Real.exp ((k : ℝ)/u) ≤ C * u^(k+2) := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hpoly (show 0 ≤ C*u^(k+2) by positivity))
    apply le_of_eq
    dsimp [C]
    rw [div_pow]
    field_simp
  have hc' : C * u^(k+2) < u^(k+1)/H := by
    apply (lt_div_iff₀ hH).mpr
    have hr := (lt_div_iff₀ (mul_pos hC hH)).mp hu
    change u*(C*H)<1 at hr
    have hmul := mul_lt_mul_of_pos_right hr (pow_pos hU (k+1))
    rw [show k+2=k+1+1 by omega,pow_succ]
    linarith only [hmul]
  exact sub_pos.mpr ((hG.trans hb).trans_lt (hc'.trans_le hF))

#print axioms Arxiv.«0911.2077».UpperHalf.endpoint_failure_each

end Arxiv.«0911.2077».UpperHalf
