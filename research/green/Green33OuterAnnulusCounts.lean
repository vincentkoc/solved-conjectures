import Green33OuterAnnulus
import Green33SquareRootWindowBounds

/-! Counts in the outer annulus keep the dependence on its starting budget. -/
namespace Green33UniformSizeWindows
open Finset
open scoped Classical
noncomputable def outerShape (b V:ℕ):ℝ:=1+(V:ℝ)/Real.sqrt ((b:ℝ)+1)

theorem one_le_outer (b V:ℕ) : 1≤outerShape b V := by
  unfold outerShape; exact le_add_of_nonneg_right (by positivity)

theorem template_outer_count {T U:ℂ} (nz:T≠0) (e:ℤ) (b V:ℕ) (vp:0<V)
    (far:2*(‖T‖^2*(|(e:ℝ)|+1)+U.im^2)≤‖T‖^2*((b:ℝ)+1)) :
    (windowCount (fun k=>∃ z:ℤ,(⌊center T U z⌋+e).toNat=k) b V:ℝ) ≤
      (7+16*‖T‖)*outerShape b V := by
  let E (k:ℕ):Prop:=∃ z:ℤ,(⌊center T U z⌋+e).toNat=k
  let R:=Real.sqrt ((b:ℝ)+1)
  have rp:0<R:=Real.sqrt_pos.mpr (by positivity)
  have vo:(1:ℝ)≤V:=by exact_mod_cast vp
  let X:=2*‖T‖*((V:ℝ)+1)/R
  have xn:0≤X:=by dsimp [X];positivity
  have cap:windowCount E b V≤1+2*(2*⌈X⌉₊+1):=template_count_of_width T U e b V _ (fun hn=>outer_width hn e b V far)
  have rr:(windowCount E b V:ℝ)≤1+2*(2*(⌈X⌉₊:ℝ)+1):=by exact_mod_cast cap
  have c:=Nat.ceil_lt_add_one xn
  have bnd:X≤4*‖T‖*((V:ℝ)/R):=by
    dsimp [X];apply (div_le_iff₀ rp).mpr
    rw [show 4*‖T‖*((V:ℝ)/R)*R=4*‖T‖*V by field_simp]
    nlinarith only [mul_le_mul_of_nonneg_left vo (norm_nonneg T)]
  have plus:0≤(V:ℝ)/R:=div_nonneg (Nat.cast_nonneg _) rp.le
  change (windowCount E b V:ℝ)≤(7+16*‖T‖)*(1+V/R)
  nlinarith only [bnd,rr,c,plus,norm_nonneg T]

#print axioms template_outer_count
end Green33UniformSizeWindows
