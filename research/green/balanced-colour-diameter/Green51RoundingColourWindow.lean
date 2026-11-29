import Green51CalibratedColourCounts

/-! # An integer rounding error bound at the prescribed critical centre -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

theorem round_profile_loss {N B y z : ℝ} (bn : 0 ≤ B) (yp : 0<y)
    (eq' : N=B*y^2) (half : y/2 ≤ z) (low : z ≤ y) (near : y-z ≤ 1) :
    0 ≤ N/(2*z^2)-B/2 ∧ N/(2*z^2)-B/2 ≤ 4*(B/y) := by
  have zp : 0<z := by linarith
  have delta : N/(2*z^2)-B/2 = B*((y-z)*(y+z))/(2*z^2) := by rw [eq'];field_simp <;> ring
  rw [delta]
  constructor
  · exact div_nonneg (mul_nonneg bn (mul_nonneg (sub_nonneg.mpr low) (by linarith))) (by positivity)
  · have sq : (y/2)^2 ≤ z^2 := pow_le_pow_left₀ (by positivity) half 2
    have short : (y-z)*(y+z) ≤ 2*y := by
      calc _ ≤ 1*(y+z) := mul_le_mul_of_nonneg_right near (by linarith)
           _ ≤ _ := by linarith
    calc _ ≤ B*(2*y)/(2*(y/2)^2) := by gcongr
         _ = _ := by field_simp <;> ring

theorem adjusted_profile (t : ℝ) :
    Tendsto (fun x : ℝ => x/(2*(colour_count x t:ℝ)^2)-load_profile x t/2) atTop (𝓝 0) := by
  have eventual : ∀ᶠ x : ℝ in atTop,
      0 ≤ x/(2*(colour_count x t:ℝ)^2)-load_profile x t/2 ∧
      x/(2*(colour_count x t:ℝ)^2)-load_profile x t/2 ≤ 4*(load_profile x t/real_colours x t) := by
    filter_upwards [(real_colours_grow t).eventually_gt_atTop 2,(profile_grows t).eventually_gt_atTop 0,
      eventually_gt_atTop (0:ℝ)] with x hy hb hx
    have sz : 0<real_colours x t := by linarith
    have sq : (real_colours x t)^2=x/load_profile x t := sq_sqrt (div_nonneg hx.le hb.le)
    have ident : x=load_profile x t*(real_colours x t)^2 := by rw [sq];field_simp
    have fl := Nat.lt_floor_add_one (real_colours x t)
    have floorpos : 1 ≤ ⌊real_colours x t⌋₊ := Nat.le_floor (by push_cast;linarith)
    have val : (colour_count x t:ℝ)=⌊real_colours x t⌋₊ := by rw [colour_count,max_eq_right floorpos]
    rw [val]
    exact round_profile_loss hb.le sz ident (by linarith) (Nat.floor_le sz.le) (by linarith)
  have z := (profile_over_colours t).const_mul 4
  rw [mul_zero] at z
  exact squeeze_zero' (eventual.mono fun _ h => h.1) (eventual.mono fun _ h => h.2) z

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.round_profile_loss
#print axioms Green51BalancedOmissions.adjusted_profile
