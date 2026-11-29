import Green51SupercriticalWindows

/-! # The sharp leading coefficient in the sufficient outside-size bound -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem logarithmic_window (k : ℕ → ℕ) {ε : ℝ} (pos : 0<ε)
    (sizes : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n ∧
      16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n) ≤ (k n:ℝ)^2) :
    Tendsto (fun n => fraction (Half n) (scale n) (k n)) atTop (𝓝 1) := by
  let a := (1+ε/2)/(1+ε)
  let c := ε^2/(4*(1+ε))
  have a₀ : 0<a := by dsimp [a]; positivity
  have a₁ : a<1 := by
    dsimp [a]
    apply (div_lt_one (by linarith)).mpr
    linarith
  have c₀ : 0<c := by dsimp [c]; positivity
  have iden : 1+c=a^2*(1+ε) := by
    dsimp [a,c]
    field_simp
    ring
  have s : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  have h : Tendsto (fun n => (8:ℝ)*(scale n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp s).const_mul_atTop (by norm_num)
  have grow : Tendsto (fun n => c*Real.log (8*(scale n:ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp h).const_mul_atTop c₀
  apply moving_window k a₀ a₁ _ grow
  filter_upwards [sizes] with n hn
  refine ⟨hn.1,hn.2.1,?_⟩
  calc
    _ = 16*(scale n:ℝ)*Real.log (8*scale n)*(1+c) := by ring
    _ = a^2*(16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n)) := by rw [iden]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.2.2 (sq_nonneg _)

end Green51SliceThreshold

#print axioms Green51SliceThreshold.logarithmic_window
