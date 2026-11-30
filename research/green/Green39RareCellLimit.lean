import Mathlib

/-! # Exponential limits for rare empty cells -/

open Real Filter Topology

namespace Green39RareCellLimit

theorem log_range {p : ℝ} (half : p≤1/2) :
    -(2*p^2) ≤ log (1-p)+p ∧ log (1-p)+p≤0 := by
  have qp : 0<1-p := by linarith
  have low := one_sub_inv_le_log_of_pos qp
  have high := log_le_sub_one_of_pos qp
  have den : 1-(1-p)⁻¹= -p/(1-p) := by field_simp;ring
  rw [den] at low
  have mul := (div_le_iff₀ qp).mp low
  constructor
  · apply le_of_mul_le_mul_right _ qp
    nlinarith only [mul,mul_nonneg (sq_nonneg p) (show 0≤1-2*p by linarith)]
  · linarith only [high]

theorem correction {ι : Type*} {l : Filter ι} {p t : ι → ℝ}
    (range : ∀ᶠ i in l, 0≤p i ∧ p i≤1/2 ∧ 0≤t i)
    (small : Tendsto (fun i => t i*(p i)^2) l (𝓝 0)) :
    Tendsto (fun i => t i*(log (1-p i)+p i)) l (𝓝 0) := by
  have low : Tendsto (fun i => -(2*(t i*(p i)^2))) l (𝓝 0) := by
    simpa only [mul_zero,neg_zero] using (small.const_mul 2).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ _
  · filter_upwards [range] with i ⟨pp,hp,tp⟩
    nlinarith only [mul_le_mul_of_nonneg_left (log_range hp).1 tp]
  · filter_upwards [range] with i ⟨pp,hp,tp⟩
    exact mul_nonpos_of_nonneg_of_nonpos tp (log_range hp).2

theorem misses {ι : Type*} {l : Filter ι} {M p : ι → ℝ} {m : ι → ℕ} {c : ℝ}
    (range : ∀ᶠ i in l, 0<M i ∧ 0≤p i ∧ p i≤1/2)
    (mean : Tendsto (fun i => (m i:ℝ)*p i-log (M i)) l (𝓝 c))
    (tiny : Tendsto (fun i => (m i:ℝ)*(p i)^2) l (𝓝 0)) :
    Tendsto (fun i => M i*(1-p i)^(m i)) l (𝓝 (exp (-c))) := by
  have error := correction (t:=fun i => (m i:ℝ)) (range.mono fun i h => ⟨h.2.1,h.2.2,by positivity⟩) tiny
  have limit := (Real.continuous_exp.tendsto _).comp (mean.neg.add error)
  simp only [add_zero] at limit
  apply limit.congr'
  filter_upwards [range] with i ⟨mp,pp,hp⟩
  have qp : 0<1-p i := by linarith
  change exp (-((m i:ℝ)*p i-log (M i))+(m i:ℝ)*(log (1-p i)+p i)) = _
  rw [show -((m i:ℝ)*p i-log (M i))+(m i:ℝ)*(log (1-p i)+p i)= log (M i)+(m i:ℝ)*log (1-p i) by ring,
    exp_add,exp_log mp,exp_nat_mul,exp_log qp]

theorem all_hit {ι : Type*} {l : Filter ι} {z : ι → ℝ} {b : ι → ℕ} {lam : ℝ}
    (zp : ∀ᶠ i in l, 0≤z i) (small : Tendsto z l (𝓝 0))
    (mean : Tendsto (fun i => (b i:ℝ)*z i) l (𝓝 lam)) :
    Tendsto (fun i => (1-z i)^(b i)) l (𝓝 (exp (-lam))) := by
  have range := zp.and (small.eventually_le_const (show (0:ℝ)<1/2 by norm_num))
  have tin := mean.mul small
  have tiny : Tendsto (fun i => (b i:ℝ)*(z i)^2) l (𝓝 0) := by
    simpa only [mul_zero,pow_two,mul_assoc] using tin
  have error := correction (t:=fun i => (b i:ℝ)) (range.mono fun i h => ⟨h.1,h.2,by positivity⟩) tiny
  have limit := (Real.continuous_exp.tendsto _).comp (mean.neg.add error)
  simp only [add_zero] at limit
  apply limit.congr'
  filter_upwards [range] with i ⟨pp,hp⟩
  have qp : 0<1-z i := by linarith
  change exp (-((b i:ℝ)*z i)+(b i:ℝ)*(log (1-z i)+z i)) = _
  rw [show -((b i:ℝ)*z i)+(b i:ℝ)*(log (1-z i)+z i)=(b i:ℝ)*log (1-z i) by ring,exp_nat_mul,exp_log qp]

#print axioms misses
#print axioms all_hit

end Green39RareCellLimit
