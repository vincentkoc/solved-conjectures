import Green51CriticalBernoulliMarks

/-! # Rare-mark and sampling errors throughout every linear vacancy regime -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology

theorem linear_error_scale {L : ℕ → ℝ} {C : ℝ} (nn : ∀ n,0≤ L n) (hc : 0≤ C)
    (cap : ∀ᶠ n : ℕ in atTop,L n≤ C*dimension n) :
    Tendsto (fun n => (L n+(L n)^2)/(2:ℝ)^n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => (C+C^2)*(dimension n)^2/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [dimension,mul_div_assoc] using (shifted_polynomial_decay 2).const_mul (C+C^2)
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (add_nonneg (nn n) (sq_nonneg _)) (by positivity)) _ lim
  filter_upwards [cap] with n h
  apply div_le_div_of_nonneg_right _ (by positivity)
  have dp : 1≤ dimension n := by unfold dimension;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have a := mul_le_mul_of_nonneg_left (show dimension n≤(dimension n)^2 by nlinarith [mul_nonneg (sub_nonneg.mpr dp) (zero_le_one.trans dp)]) hc
  have b := pow_le_pow_left₀ (nn n) h 2
  rw [mul_pow] at b
  linarith

theorem linear_mark_budget (p : ℕ → Set.Icc (0:ℝ) 1) {C : ℝ} (hc : 0≤ C)
    (cap : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)≤ C*dimension n) :
    (∀ᶠ n : ℕ in atTop,(mark n (p n):ℝ)≤1/2) ∧
    Tendsto (fun n : ℕ => ((sites n).card:ℝ)*(mark n (p n):ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => (hole_mean n (p n)*(1-(mark n (p n):ℝ))+(hole_mean n (p n))^2)/(2:ℝ)^(n+2)) atTop (𝓝 0) ∧
    Tendsto (fun n => budget n (p n)) atTop (𝓝 0) := by
  let L (n : ℕ) := hole_mean n (p n)
  let q (n : ℕ) := (mark n (p n):ℝ)
  have nn (n : ℕ) : 0≤ L n := mul_nonneg (Nat.cast_nonneg _) (mark n (p n)).2.1
  have z := linear_error_scale nn hc cap
  have qc (n : ℕ) : q n≤ L n/(2:ℝ)^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    have size : 2^n≤(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (show (2:ℝ)^n≤(sites n).card by exact_mod_cast size) (mark n (p n)).2.1)
  refine ⟨?_,?_,?_,polynomial_decay 1 hc L (Eventually.of_forall nn) (by simpa [dimension] using cap)⟩
  · filter_upwards [z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn
    exact (qc n).trans ((div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)).trans hn.le)
  · apply squeeze_zero' (Eventually.of_forall fun n => by positivity) (Eventually.of_forall fun n => ?_) z
    calc
      _ = L n*q n := by dsimp [L,q];rw [←mark_mean];ring
      _ ≤ L n*(L n/2^n) := mul_le_mul_of_nonneg_left (qc n) (nn n)
      _ ≤ (L n+(L n)^2)/2^n := by rw [←mul_div_assoc,←sq];gcongr;linarith [nn n]
  · apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (add_nonneg (mul_nonneg (nn n) (sub_nonneg.mpr (mark n (p n)).2.2)) (sq_nonneg _)) (by positivity)) (Eventually.of_forall fun n => ?_) z
    have a := mul_le_mul_of_nonneg_left (show 1-(mark n (p n):ℝ)≤1 by linarith [(mark n (p n)).2.1]) (nn n)
    change (L n*(1-q n)+(L n)^2)/_≤_
    apply div_le_div₀ (add_nonneg (nn n) (sq_nonneg _)) _ (by positivity) (by rw [pow_add];norm_num)
    dsimp [q]
    linarith

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.linear_error_scale
#print axioms Green51FixedCodimensionFlats.linear_mark_budget
