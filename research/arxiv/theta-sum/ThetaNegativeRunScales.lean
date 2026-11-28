import ThetaNegativeRunBudget

/-! Real-variable estimates converting the allocation budget to the
length of the interval and to the required negative theta threshold. -/
namespace Arxiv.«2501.03234».ThetaNegativeRunScales
open Filter Finset Real ThetaNegativeRunBudget
open scoped Topology
noncomputable section

theorem choose_parameters {c θ : ℝ} (hc : 0<c) (h : c<θ*log 2/2) :
    ∃ P : ℕ,3≤P ∧ ∃ K U b : ℝ,0<K ∧ K<U ∧ 1<b ∧ c*U*b<θ ∧ 2<K*log (2-1/(P:ℝ)) := by
  have hlog : 0<log 2 := by positivity
  have h₀ : 2/log 2<θ/c := by rw [div_lt_div_iff₀ hlog hc];linarith
  obtain ⟨K,hK,hu⟩ := exists_between h₀
  obtain ⟨U,hU,hU'⟩ := exists_between hu
  have hK₀ : 0<K := (by positivity : 0<2/log 2).trans hK
  have hCU : 0<c*U := mul_pos hc (hK₀.trans hU)
  have hl : 1<θ/(c*U) := by rw [lt_div_iff₀ hCU,one_mul];linarith only [(lt_div_iff₀ hc).mp hU']
  obtain ⟨b,hb,hb'⟩ := exists_between hl
  have hinv : Tendsto (fun p : ℕ => 1/(p:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have H := (((tendsto_const_nhds (x:=(2:ℝ))).sub hinv).log (by norm_num)).const_mul K
  simp only [sub_zero] at H
  obtain ⟨P,hp,hm⟩ := ((eventually_ge_atTop 3).and (H.eventually_const_lt ((div_lt_iff₀ hlog).mp hK))).exists
  exact ⟨P,hp,K,U,b,hK₀,hU,hb,by linarith only [(lt_div_iff₀ hCU).mp hb'],hm⟩

theorem gain {P : ℕ} (hP : 3≤P) {K A : ℝ} (hA : 0≤A) (hK : 2<K*log (2-1/(P:ℝ))) :
    ∀ᶠ X : ℕ in atTop,∀ n : ℕ,1<n → n≤2*X →
    1+4*(4+A)*(1+log n)^2≤(2-1/(P:ℝ))^(digits K X) := by
  let a : ℝ := 2-1/(P:ℝ)
  have hp : (1:ℝ)<P := by exact_mod_cast (show 1<P by omega)
  have ha : 1<a := by have h := (div_lt_one (by positivity : (0:ℝ)<P)).mpr hp;dsimp [a];linarith
  have he : 0<K*log a-2 := by change 2<K*log a at hK;linarith
  have hh := (tendsto_rpow_atTop he).comp L_top
  filter_upwards [hh.eventually_ge_atTop (1+36*(4+A)),L_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hX hL hX' n hn hx
  have hl : 0<L X := by linarith
  have hlogs : 1+log n≤3*L X := by
    have h := log_le_log (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ)) (show (n:ℝ)≤2*(X:ℝ) by exact_mod_cast hx)
    rw [log_mul (by norm_num) (by positivity)] at h
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change 1≤log X at hL;dsimp [L];linarith
  have hn' : 0≤1+log n := by have := log_nonneg (by exact_mod_cast hn.le : (1:ℝ)≤n);linarith
  have hh₁ := pow_le_pow_left₀ hn' hlogs 2
  have hh₂ : 1+4*(4+A)*(1+log n)^2 ≤ (1+36*(4+A))*(L X)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh₁ (by linarith : 0≤4*(4+A)),one_le_pow₀ hL (n:=2)]
  apply hh₂.trans
  calc _ ≤ (L X)^(K*log a-2)*(L X)^2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
       _ = (L X)^(K*log a) := by rw [←rpow_two (L X),←rpow_add hl,sub_add_cancel]
       _ = a^(K*T X) := by rw [rpow_def_of_pos hl,rpow_def_of_pos (by linarith : 0<a)];dsimp [T];congr 1;ring
       _ ≤ a^(digits K X) := by rw [←rpow_natCast];exact rpow_le_rpow_of_exponent_le ha.le (Nat.le_ceil _)

theorem fit_count {c α θ : ℝ} (hc : 0<c) (ha : α<θ) (hθ : 0<θ) :
    ∀ᶠ X : ℕ in atTop,∀ Y t r : ℕ,0<Y → (t:ℝ)*log Y≤α*L X → (r:ℝ)≤c*L X →
      (2*(Y^t:ℕ)+2*r:ℕ)≤(X:ℝ)^θ := by
  have H := (tendsto_rpow_atTop (sub_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have G := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ((isLittleO_log_rpow_atTop hθ).bound (show 0<1/(4*c) by positivity))
  filter_upwards [H.eventually_ge_atTop 4,G,L_top.eventually_ge_atTop 1,T_top.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hX hG hl ht hX' Y t r hy hy' hr
  have hx : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hyv : 0<(Y:ℝ) := by exact_mod_cast hy
  have hh : ((Y:ℝ)^t)≤(X:ℝ)^α := by
    rw [←log_le_log_iff (pow_pos hyv _) (rpow_pos_of_pos hx _),log_pow,log_rpow hx]
    change (t:ℝ)*log Y≤α*log X at hy';linarith only [hy']
  have h₁ := mul_le_mul_of_nonneg_right hX (rpow_nonneg hx.le α)
  change 4*(X:ℝ)^α≤(X:ℝ)^(θ-α)*(X:ℝ)^α at h₁
  rw [←rpow_add hx,sub_add_cancel] at h₁
  change ‖log (X:ℝ)‖≤1/(4*c)*‖(X:ℝ)^θ‖ at hG
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by exact le_trans (by norm_num : (0:ℝ)≤1) hl),
    abs_of_nonneg (rpow_nonneg hx.le _),one_div,inv_mul_eq_div] at hG
  have h₂ := (le_div_iff₀ (by positivity : 0<4*c)).mp hG
  push_cast
  change log (X:ℝ)*(4*c)≤(X:ℝ)^θ at h₂
  dsimp [L] at hr
  linarith only [h₁,h₂,hr,hh]

theorem fit {c α θ : ℝ} (hc : 0<c) (ha : α<θ) (hθ : 0<θ) :
    ∀ᶠ X : ℕ in atTop,∀ Y t : ℕ,0<Y → (t:ℝ)*log Y≤α*L X →
      (2*(Y^t:ℕ)+2*length c X:ℕ)≤(X:ℝ)^θ := by
  filter_upwards [fit_count hc ha hθ,L_top.eventually_ge_atTop 1,T_top.eventually_ge_atTop 1] with X hh hl ht Y t hy hb
  apply hh Y t _ hy hb
  have hr : (length c X:ℝ)≤c*L X/(T X)^2 := Nat.floor_le (by positivity)
  exact hr.trans (div_le_self (by positivity) (one_le_pow₀ ht))

#print axioms choose_parameters
#print axioms gain
#print axioms fit
end
end Arxiv.«2501.03234».ThetaNegativeRunScales
