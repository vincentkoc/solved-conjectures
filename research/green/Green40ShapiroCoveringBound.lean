import Green40ArbitraryPatchDensity
import Green40CoveringBlockLimits
import Green40ContractiveLengthRecursion

/-! # Shapiro's arbitrary covering-code bound for the binary Hamming cube

Theorem 1.1 of Shapiro, arXiv:2605.19094, specialized to alphabet size two.
The length limsup bounds the liminf used in Green's arbitrary-subset variant.
-/

open Filter Topology Green40 Green40ArbitraryPatchDensity Green40CoveringBlockLimits
  Green40ContractiveLengthRecursion Green40BallVolumeGrowth
open scoped ENNReal

namespace Green40ShapiroCoveringBound

noncomputable def bound (R : ℕ) (x y : ℝ) :=
  x*(y/(y-1))^R/(1-Real.exp (-x)*y^R)

theorem length_bound (R : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 1 < y)
    (con : Real.exp (-x)*y^R < 1) :
    limsup (fun n => minDensityFinset n R) atTop ≤ ENNReal.ofReal (bound R x y) := by
  let l := long y
  let t := short y
  let V := fun n => (vol R n : ℝ)
  have yp : 0<y := zero_lt_one.trans hy
  have ts : 0<1/y := by positivity
  have ls : 0<1-1/y := sub_pos.mpr ((div_lt_one yp).mpr hy)
  have tu := grow_of_scale ts (short_scale hy)
  have lu := grow_of_scale ls (long_scale hy)
  have tr : Tendsto (fun n => V n/V (t n)) atTop (𝓝 (y^R)) := by
    simpa only [one_div,inv_inv] using relative_volume R ts tu (short_scale hy)
  have lr : Tendsto (fun n => V n/V (l n)) atTop (𝓝 ((y/(y-1))^R)) := by
    have eq : 1/(1-1/y)=y/(y-1) := by field_simp
    rw [←eq]
    exact relative_volume R ls lu (long_scale hy)
  let A := fun n => (x+V (l n)/(2:ℝ)^(l n))*(V n/V (l n))
  let B := fun n => Real.exp (-x)*(V n/V (t n))
  have ha : Tendsto A atTop (𝓝 (x*(y/(y-1))^R)) := by
    have hat := (tendsto_const_nhds (x:=x)).add ((ball_fraction_zero R).comp lu)
    rw [add_zero] at hat
    exact hat.mul lr
  have hb : Tendsto B atTop (𝓝 (Real.exp (-x)*y^R)) := tr.const_mul _
  have down : ∀ᶠ n in atTop, t n<n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (Nat.floor_lt (div_nonneg (Nat.cast_nonneg _) yp.le)).mpr
      (div_lt_self (by positivity) hy)
  have recur (n : ℕ) : density R n ≤ A n+B n*density R (t n) := by
    have eq : l n+t n=n := Nat.sub_add_cancel (short_le hy.le n)
    simpa only [eq] using density_recursion R (l n) (t n) hx.le
  have bp (n : ℕ) : 0 ≤ B n := by dsimp [B,V]; positivity
  obtain ⟨⟨M,cap⟩,h⟩ := contraction (density_nonneg R) bp (by positivity) con ha hb tu down
    (Eventually.of_forall recur)
  have lift := ENNReal.ofReal_limsup (isCoboundedUnder_le_of_le atTop (density_nonneg R))
    (isBoundedUnder_of_eventually_le (Eventually.of_forall cap))
  simpa only [original_density,←lift] using (show ENNReal.ofReal (limsup (density R) atTop) ≤
    ENNReal.ofReal (bound R x y) from ENNReal.ofReal_le_ofReal h)

theorem green_liminf_bound (R : ℕ) {x y : ℝ} (hx : 0<x) (hy : 1<y)
    (con : Real.exp (-x)*y^R<1) : f_tilde R ≤ ENNReal.ofReal (bound R x y) :=
  (liminf_le_limsup (f:=atTop) (u:=fun n => minDensityFinset n R)).trans (length_bound R hx hy con)

#print axioms length_bound
#print axioms green_liminf_bound

end Green40ShapiroCoveringBound
