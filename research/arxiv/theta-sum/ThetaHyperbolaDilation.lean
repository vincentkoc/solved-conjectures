import ThetaOddHyperbolaCount

/-! Dilation estimates for counting functions at the scale H log H. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHyperbolaDilation
open ThetaOddHyperbolaCount

lemma log_top : Tendsto (fun H : ℕ => 1+log H) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma scale_pos {H : ℕ} (h : 0<H) : 0< scale H := by
  apply mul_pos (Nat.cast_pos.mpr h)
  linarith [log_nonneg (show (1:ℝ)≤H by exact_mod_cast h)]

theorem dilation {ι : Type*} {l : Filter ι} {U H : ι → ℕ} {a : ℝ} (ha : 0<a)
    (hH : Tendsto H l atTop) (h : Tendsto (fun i => (U i:ℝ)/H i) l (𝓝 a)) :
    Tendsto U l atTop ∧ Tendsto (fun i => scale (U i)/scale (H i)) l (𝓝 a) := by
  have B := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hH
  have hpos := hH.eventually_gt_atTop 0
  have grow : Tendsto (fun i => (U i:ℝ)) l atTop := by
    apply (h.pos_mul_atTop ha B).congr'
    filter_upwards [hpos] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hi.ne')
  have ug := (tendsto_natCast_atTop_iff (R:=ℝ)).mp grow
  refine ⟨ug,?_⟩
  have Z := ((Real.continuousAt_log ha.ne').tendsto.comp h).div_atTop (log_top.comp hH)
  have A := h.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.add Z)
  rw [add_zero,mul_one] at A
  apply A.congr'
  filter_upwards [hpos,ug.eventually_gt_atTop 0] with i hi u
  dsimp only [Function.comp_apply]
  rw [log_div (Nat.cast_ne_zero.mpr u.ne') (Nat.cast_ne_zero.mpr hi.ne')]
  unfold scale
  have s : 0<1+log (H i) := by linarith [log_nonneg (show (1:ℝ)≤H i by exact_mod_cast hi)]
  field_simp
  ring

lemma floor_ratio {t : ℕ} (ht : 0<t) :
    Tendsto (fun H : ℕ => (↑(H/t):ℝ)/H) atTop (𝓝 ((t:ℝ)⁻¹)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show 0≤(t:ℝ)⁻¹ by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr
  intro H
  simp only [Function.comp_apply,← div_eq_inv_mul,Nat.floor_div_eq_div]

theorem term_limit {t : ℕ} (ht : 0<t) :
    Tendsto (fun H : ℕ => (raw (H/t):ℝ)/scale H) atTop (𝓝 ((1/4:ℝ)/t)) := by
  have ⟨g,L⟩ := dilation (inv_pos.mpr (Nat.cast_pos.mpr ht)) tendsto_id (floor_ratio ht)
  have C := (normalized.comp g).mul L
  rw [←div_eq_mul_inv] at C
  apply C.congr'
  filter_upwards [g.eventually_gt_atTop 0] with H hi
  dsimp only [Function.comp_apply,id_eq]
  field_simp [(scale_pos hi).ne']

theorem term_bound {H t : ℕ} (hH : 0<H) (ht : 0<t) :
    (raw (H/t):ℝ)/scale H≤4/t := by
  by_cases h : H/t=0
  · simp [h,raw,half];positivity
  have hp := Nat.pos_of_ne_zero h
  have hl := (abs_le.mp (main_bound hp)).2
  have z := log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast Nat.div_le_self H t : ((H/t:ℕ):ℝ)≤H)
  have l := log_nonneg (show (1:ℝ)≤H by exact_mod_cast hH)
  have ha : (H/t:ℕ)*(t:ℝ)≤H := by exact_mod_cast Nat.div_mul_le_self H t
  have logp : 0≤1+log H := by linarith
  rw [div_le_div_iff₀ (scale_pos hH) (Nat.cast_pos.mpr ht)]
  unfold scale at *
  have tmp : (raw (H/t):ℝ)≤4*(H/t:ℕ)*(1+log H) := by
    nlinarith only [hl,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (H/t)),
      mul_nonneg (Nat.cast_nonneg (H/t)) l,Nat.cast_nonneg (α:=ℝ) (H/t)]
  nlinarith only [mul_le_mul_of_nonneg_right tmp (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right ha logp]

#print axioms dilation
#print axioms term_limit
#print axioms term_bound
end Arxiv.«2501.03234».ThetaHyperbolaDilation
