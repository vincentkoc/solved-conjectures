import Green3ComponentTailLimits
import Green3OptimalComponentMeasure

/-! # Sharp asymptotic loss for a finite number of product-free intervals -/

namespace Green3SharpComponentDeficit

open Real Filter Set Green3ComponentDeficitScales Green3ComponentTailLimits
open Green3OptimalComponentMeasure Green3FinitePrefixEnvelope
open scoped Topology

noncomputable def lowerTest (n : ℕ) : ℝ :=
  let d := edge lowTime n
  min (((1-d)/scale n)^2/9) (d*(d^(3*n)/(scale n)^2)/3)

noncomputable def upperTest (n : ℕ) : ℝ :=
  let d := edge highTime n
  ((1-d)/scale n)^2/(3*(1+d+d^2)) + d*(d^(3*n)/(scale n)^2)/(1+d+d^2)

theorem lower_limit : Tendsto lowerTest atTop (𝓝 (4/81)) := by
  have a := ((response low_ratio).pow 2).div_const 9
  have b := ((edge_one low_ratio).mul low_tail_ratio).div_const 3
  have h := a.min b
  convert h using 1 <;> first | rfl | norm_num

theorem upper_limit : Tendsto upperTest atTop (𝓝 (4/81)) := by
  have d := edge_one high_ratio
  have f := ((tendsto_const_nhds (x := (1:ℝ))).add d).add (d.pow 2)
  have a := ((response high_ratio).pow 2).div ((tendsto_const_nhds (x := (3:ℝ))).mul f) (by norm_num)
  have b := (d.mul high_tail_ratio).div f (by norm_num)
  convert a.add b using 1 <;> first | rfl | norm_num

theorem lower_bound : ∀ᶠ n in atTop, lowerTest n ≤ (1/3-maximum n)/(scale n)^2 := by
  filter_upwards [edge_unit low_ratio,positive_scale] with n hd hs
  let d := edge lowTime n
  let s := scale n
  have hn : 0<s := hs
  apply (le_div_iff₀ (sq_pos_of_pos hs)).mpr
  apply le_trans _ (lower (k := n) hd)
  apply le_min
  · calc
      lowerTest n*s^2 ≤ (((1-d)/s)^2/9)*s^2 :=
        mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)
      _ = (1-d)^2/9 := by field_simp
  · calc
      lowerTest n*s^2 ≤ (d*(d^(3*n)/s^2)/3)*s^2 :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
      _ = d*d^(3*n)/3 := by field_simp

theorem upper_bound : ∀ᶠ n in atTop, (1/3-maximum n)/(scale n)^2 ≤ upperTest n := by
  filter_upwards [edge_unit high_ratio,positive_scale] with n hd hs
  let d := edge highTime n
  have hd0 : 0≤d := hd.1
  have hden : 0<1+d+d^2 := by positivity
  obtain ⟨_,_,_,cap⟩ := optimizer n
  calc
    _ ≤ (1/3-profile n d)/(scale n)^2 := by gcongr; exact cap d hd
    _ = upperTest n := by
      rw [deficit hd0]
      change (_+_)/(scale n)^2=((1-d)/scale n)^2/(3*(1+d+d^2))+d*(d^(3*n)/(scale n)^2)/(1+d+d^2)
      field_simp

theorem asymptotic : Tendsto (fun n : ℕ => (1/3-maximum n)/(Real.log n/n)^2)
    atTop (𝓝 (4/81)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' lower_limit upper_limit lower_bound upper_bound

end Green3SharpComponentDeficit

#print axioms Green3SharpComponentDeficit.asymptotic
