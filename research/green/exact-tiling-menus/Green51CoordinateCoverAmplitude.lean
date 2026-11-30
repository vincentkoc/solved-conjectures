import Green51IndependentCoverCoordinates
import Green51ConditionedCoverProbability

/-! # Exact success probability on a product of finite groups -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical Pointwise

theorem coordinate_fraction (X : Type*) [AddGroup X] [DecidableEq X] [Fintype X] {b L : ℕ}
    (sz : Fintype.card X=b) (bp : 0<b) (lp : 0<L) :
    distinct_draw (b^L) b*success_fraction (coordinate_menu X L) b=1-(1-hit_rate b)^L := by
  have eq : Fintype.card (Fin L → X)=b^L := by simp [sz]
  have room : b≤Fintype.card (Fin L → X) := by rw [eq];exact Nat.le_self_pow lp.ne' b
  rw [←eq,conditioned_fraction _ room,eq]
  let N : ℝ := (b:ℝ)^b
  have np : 0<N := by dsimp [N];positivity
  have le := Nat.factorial_le_pow b
  have num : ((covers (coordinate_menu X L) b).card:ℝ)*b.factorial+
      ((b:ℝ)^b-b.factorial)^L=((b:ℝ)^b)^L := by
    exact_mod_cast (show (covers (coordinate_menu X L) b).card*b.factorial+(b^b-b.factorial)^L=(b^b)^L
      from exact_count X sz)
  have factor : (1-hit_rate b)^L=(N-b.factorial)^L/N^L := by
    rw [←div_pow];congr 1;dsimp [hit_rate,N];field_simp
  rw [factor]
  push_cast
  rw [←pow_mul,mul_comm L b,pow_mul]
  change _/N^L=1-_/N^L
  have nlp : 0<N^L := pow_pos np _
  apply (div_eq_iff nlp.ne').mpr
  rw [sub_mul,one_mul,div_mul_cancel₀ _ nlp.ne']
  linarith only [num]

theorem cube_draw_limit (b L : ℕ → ℕ) (gb : Tendsto b atTop atTop) (large : ∀ᶠ r in atTop,3≤L r) :
    Tendsto (fun r => distinct_draw ((b r)^(L r)) (b r)) atTop (𝓝 1) := by
  have small : Tendsto (fun r => 1/(b r:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp gb
  have low := (tendsto_const_nhds (x:=(1:ℝ))).sub small
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [gb.eventually_gt_atTop 0,large] with r bp hL
    have pos : 0<(b r)^(L r) := Nat.pow_pos bp
    have room := Nat.le_self_pow (by omega : L r≠0) (b r)
    have three : (b r)^3≤(b r)^(L r) := Nat.pow_le_pow_right bp hL
    have den : (0:ℝ)<((b r)^(L r):ℕ) := by exact_mod_cast pos
    have cmp : (b r:ℝ)^2/((b r)^(L r):ℕ)≤1/b r := by
      apply (div_le_div_iff₀ den (by positivity)).mpr
      rw [one_mul,←pow_succ]
      exact_mod_cast three
    exact (sub_le_sub_left cmp 1).trans (birthday_lower pos room)
  · filter_upwards [gb.eventually_gt_atTop 0] with r bp using draw_upper (Nat.pow_pos bp) _

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.coordinate_fraction
#print axioms Green51ExactTilingMenus.cube_draw_limit
