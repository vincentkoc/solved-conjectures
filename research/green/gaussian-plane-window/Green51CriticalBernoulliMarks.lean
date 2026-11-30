import Green51CriticalVacancyScale
import Green51MesoscopicOmissionRate

/-! # Sparse-mark bounds at the hyperplane transition -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Green51GrowingOmissionLaw
open scoped Topology

noncomputable def mark (n : ℕ) (p : Set.Icc (0:ℝ) 1) : Set.Icc (0:ℝ) 1 :=
  ⟨vacancy n p,pow_nonneg (single_cell_unit p.2.1 p.2.2).1 _,pow_le_one₀ (single_cell_unit p.2.1 p.2.2).1 (single_cell_unit p.2.1 p.2.2).2⟩

theorem mark_mean (n : ℕ) (p : Set.Icc (0:ℝ) 1) :
    ((sites n).card:ℝ)*(mark n p:ℝ)=hole_mean n p := rfl

theorem critical_marks (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x)) :
    (∀ᶠ n : ℕ in atTop,1≤ hole_mean n (p n)) ∧
    (∀ᶠ n : ℕ in atTop,(mark n (p n):ℝ)≤1/2) ∧
    Tendsto (fun n : ℕ => ((sites n).card:ℝ)*(mark n (p n):ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => budget n (p n)) atTop (𝓝 0) := by
  let L (n : ℕ) := hole_mean n (p n)
  let q (n : ℕ) := (mark n (p n):ℝ)
  have cap : ∀ᶠ n : ℕ in atTop,L n≤2*dimension n := by
    filter_upwards [(relative_mean center).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with n h
    exact ((div_lt_iff₀ (by unfold dimension;positivity)).mp h).le
  have minSize (n : ℕ) : (2:ℝ)^n≤(sites n).card := by
    have bound : 2^n≤(sites n).card := by rw [sites_card];have := Nat.two_pow_pos n;omega
    exact_mod_cast bound
  have qcap (n : ℕ) (upper : L n≤2*dimension n) : q n≤2*dimension n/2^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    have b := mul_le_mul_of_nonneg_right (minSize n) (mark n (p n)).2.1
    calc
      q n*2^n = 2^n*q n := mul_comm _ _
      _ ≤ ((sites n).card:ℝ)*q n := b
      _ = L n := rfl
      _ ≤ _ := upper
  have lim₁ : Tendsto (fun n : ℕ => 2*dimension n/2^n) atTop (𝓝 0) := by
    simpa [dimension,mul_div_assoc] using (shifted_polynomial_decay 1).const_mul (2:ℝ)
  have lim₂ : Tendsto (fun n : ℕ => 4*(dimension n)^2/2^n) atTop (𝓝 0) := by
    simpa [dimension,mul_div_assoc] using (shifted_polynomial_decay 2).const_mul (4:ℝ)
  have live := (mean_grows center).eventually_ge_atTop 1
  refine ⟨live,?_,?_,?_⟩
  · filter_upwards [cap,lim₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n h b
    exact (qcap n h).trans b.le
  · apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) _ lim₂
    filter_upwards [cap] with n h
    have step := mul_le_mul h (qcap n h) (mark n (p n)).2.1 (by unfold dimension;positivity)
    calc
      _ = L n*q n := by dsimp [L,q];rw [← mark_mean];ring
      _ ≤ _ := step
      _ = _ := by ring
  · apply polynomial_decay 1 (C:=2) (by norm_num) L
    · exact live.mono fun n h => zero_le_one.trans h
    · simpa [dimension] using cap

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.mark_mean
#print axioms Green51GaussianPlaneWindow.critical_marks
