import EmirpPrimeCellPacking
import EmirpReversedPrefixUnits

/-! A finite union of decimal prime rectangles has mass proportional to its area. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

noncomputable def weight (r : ℕ) : ℝ := log (10^r:ℕ)/(10^r:ℕ)

theorem change_scale (r : ℕ) {f : ℕ → ℝ} {L : ℝ}
    (limit : Tendsto (fun h => f h*weight h) atTop (𝓝 L)) :
    Tendsto (fun h => f h*weight (r+h)) atTop (𝓝 (L/(10^r:ℕ))) := by
  have grow : Tendsto (fun h : ℕ => ((10^h:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(10:ℕ)))
  have small : Tendsto (fun h : ℕ => log (10^r:ℕ)/log (10^h:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp grow)
  have rat := ((tendsto_const_nhds (x:=(1:ℝ))).add small).div_const ((10^r:ℕ):ℝ)
  have all := limit.mul rat
  rw [add_zero,mul_one_div] at all
  apply all.congr'
  filter_upwards [grow.eventually_gt_atTop 1] with h gt
  have lg : log (10^h:ℕ)≠0 := (log_pos gt).ne'
  change f h * weight h * ((1+log (10^r:ℕ)/log (10^h:ℕ))/(10^r:ℕ))=_
  unfold weight
  rw [pow_add,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  field_simp
  ring

noncomputable def boxTotal (S : Finset (ℕ × ℕ)) (U V H : ℕ) :=
  ∑ z∈S, (cell (U+z.1) (V+z.2) H).card

theorem digit_cell_bound {b r i : ℕ} (digit : b<10) (idx : i<10^r) : b*10^r+i<10^(r+1) := by
  rw [pow_succ']
  have := Nat.mul_le_mul_right (10^r) digit
  nlinarith

theorem box_mass (ap : ProgressionCounts) (S : Finset (ℕ × ℕ)) {b d r : ℕ}
    (bpos : 0<b) (bd : b<10) (dd : d<10) (unit : d.Coprime 10)
    (inside : ∀ z∈S, z.1<10^r ∧ z.2<10^r) :
    Tendsto (fun h : ℕ => (boxTotal S (b*10^r) (d*10^r) (10^h):ℝ)*weight (r+h))
      atTop (𝓝 ((S.card:ℝ)/(4*(10^r:ℕ)^2))) := by
  have one (z : ℕ×ℕ) (hz : z∈S) : Tendsto (fun h : ℕ =>
      ((cell (b*10^r+z.1) (d*10^r+z.2) (10^h)).card:ℝ)*weight h)
      atTop (𝓝 (1/(4*(10^r:ℕ)))) := by
    obtain ⟨i,j⟩ := inside z hz
    have lower : 10^r ≤ b*10^r+z.1 :=
      (Nat.le_mul_of_pos_left _ bpos).trans (Nat.le_add_right _ _)
    have res := cell_limit (r:=r) (u:=b*10^r+z.1) (v:=d*10^r+z.2) ap lower
      (digit_cell_bound bd i) (digit_cell_bound dd j) (cell_unit dd unit j)
    simpa only [weight,decimal_totient,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using res
  have sum := tendsto_finsetSum S one
  have localLimit : Tendsto (fun h : ℕ => (boxTotal S (b*10^r) (d*10^r) (10^h):ℝ)*weight h)
      atTop (𝓝 ((S.card:ℝ)*(1/(4*(10^r:ℕ))))) := by
    simpa only [boxTotal,Nat.cast_sum,sum_mul,sum_const,nsmul_eq_mul] using sum
  convert change_scale r localLimit using 2
  ring

#print axioms Emirp.Orientation.change_scale
#print axioms Emirp.Orientation.box_mass

end Emirp.Orientation
