import Green33QuadraticTemplateCounts
/-! At large budget b the radial derivative of the quadratic template
bounds each side of a length-V annulus by O((V+1)/√(b+1)). -/
namespace Green33UniformSizeWindows
open Finset

private theorem scale_axis {T U:ℂ} (nz:T≠0) (z:ℤ) :
    ‖T‖^2*center T U z=((z:ℝ)-U.re)^2+U.im^2 := by
  simp only [center,div_pow,axis_square]
  field_simp [norm_ne_zero_iff.mpr nz]

private theorem inner_radius {T U:ℂ} (nz:T≠0) (z e:ℤ) (b i:ℕ) (bp:0<b+i)
    (read:(⌊center T U z⌋+e).toNat=b+i)
    (far:2*(‖T‖^2*(|(e:ℝ)|+1)+U.im^2)≤‖T‖^2*((b:ℝ)+1)) :
    ‖T‖*Real.sqrt ((b:ℝ)+1) ≤ 2*|(z:ℝ)-U.re| := by
  have floor : (⌊center T U z⌋ : ℤ)+e=(b:ℤ)+i := by omega
  have fl : ((⌊center T U z⌋:ℤ):ℝ)+(e:ℝ)=(b:ℝ)+i := by exact_mod_cast floor
  have lo : (b:ℝ)-|(e:ℝ)| ≤ center T U z := by
    linarith only [fl,Int.floor_le (center T U z),le_abs_self (e:ℝ),Nat.cast_nonneg (α:=ℝ) i]
  have ax:=scale_axis (U:=U) nz z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),sq_abs]
  nlinarith only [ax,far,mul_le_mul_of_nonneg_left lo (sq_nonneg ‖T‖),sq_nonneg ((z:ℝ)-U.re)]

private theorem same_side_sum (x y:ℝ) (same:0≤x*y) : |x|≤|x+y| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  nlinarith only [same,sq_nonneg y]

theorem outer_width {T U:ℂ} (nz:T≠0) (e:ℤ) (b V:ℕ)
    (far:2*(‖T‖^2*(|(e:ℝ)|+1)+U.im^2)≤‖T‖^2*((b:ℝ)+1)) :
    widthAt T U e b V ⌈2*‖T‖*((V:ℝ)+1)/Real.sqrt ((b:ℝ)+1)⌉₊ := by
  intro z y i j iz jz ip jp hi hj side
  have win:=center_interval z y e b V i j iz jz ip jp hi hj
  have lb:‖T‖*Real.sqrt ((b:ℝ)+1) ≤ 2*|((z:ℝ)-U.re)+((y:ℝ)-U.re)| :=
    (inner_radius nz z e b i ip hi far).trans (mul_le_mul_of_nonneg_left (same_side_sum _ _ side) (by norm_num))
  have id : ((z:ℝ)-y)*(((z:ℝ)-U.re)+((y:ℝ)-U.re))=‖T‖^2*(center T U z-center T U y) := by
    rw [mul_sub,scale_axis nz z,scale_axis nz y];ring
  have mags:=congrArg abs id
  simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖T‖)] at mags
  have cap:=mul_le_mul_of_nonneg_left win (sq_nonneg ‖T‖)
  have bounds:=mul_le_mul_of_nonneg_left lb (abs_nonneg ((z:ℝ)-y))
  have tr := norm_pos_iff.mpr nz
  have rad : 0<Real.sqrt ((b:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
  have upper : |(z:ℝ)-y| ≤ 2*‖T‖*((V:ℝ)+1)/Real.sqrt ((b:ℝ)+1) := by
    apply (le_div_iff₀ rad).mpr
    apply (le_of_mul_le_mul_left (a:=‖T‖) _ tr)
    nlinarith only [bounds,mags,cap]
  exact_mod_cast upper.trans (Nat.le_ceil _)

#print axioms outer_width
end Green33UniformSizeWindows
