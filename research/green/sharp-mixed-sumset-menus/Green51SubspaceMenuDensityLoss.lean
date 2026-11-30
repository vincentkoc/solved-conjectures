import Green51CompressedTemplateDensities

/-! # A density loss for an adaptive subspace in a small exponential menu -/

open scoped Pointwise

open Finset Filter Topology Real Green51CrossSumProfiles
namespace Green51SharpMixedMenus
open scoped Classical Pointwise

theorem template_law (h : ℕ) (hp : 0<h) :
    Tendsto (fun r => (single_count
      (worst_template (space_group h r) (2^(marked h r)) (budget h r-marked h r) (1-share h) (share h/32))
      (budget h r-marked h r) (1-share h) (share h/32):ℝ)/
      ((Fintype.card (space_group h r)).choose (budget h r-marked h r):ℝ)) atTop (𝓝 0) := by
  let a (r : ℕ) := 2^(marked h r)
  let t (r : ℕ) := budget h r-marked h r
  have ga : Tendsto a atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (show 1<(2:ℕ) by decide)).comp (marked_grows h)
  have gt : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono (f:=marked h) _ (marked_grows h)
    intro r
    have q : 1<2^h := Nat.one_lt_two_pow_iff.mpr hp.ne'
    dsimp [t];rw [(size_relation hp r).2]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have gn : Tendsto (fun r => Fintype.card (space_group h r)) atTop atTop :=
    tendsto_atTop_mono (fun r => (sample_room h r).2) ga
  refine worst_rate a t (sub_nonneg.mpr (share_le_one h)) (by have p := share_positive h;positivity)
    gn ga gt (Eventually.of_forall fun r => ⟨(sample_room h r).2,(Nat.sub_le ..).trans (sample_room h r).1⟩) ?_
  exact tendsto_const_nhds.congr (fun r => (remaining_density h r).symm)

theorem smaller_sumset (h : ℕ) (hp : 0<h) :
    Tendsto (fun r => ((too_large (menu h r) (budget h r) (1-exp (-1)-share h/8)).card:ℝ)/
      ((Fintype.card (space_group h r)).choose (budget h r):ℝ)) atTop (𝓝 0) := by
  have hi := (tendsto_const_nhds (x:=(2:ℝ))).mul (template_law h hp)
  rw [mul_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · exact Eventually.of_forall fun r => by positivity
  apply Eventually.of_forall
  intro r
  exact clustered_fraction (menu h r) (lam:=1-share h) (ε:=share h/32)
    (sub_nonneg.mpr (share_le_one h)) (sample_room h r).2 (sample_room h r).1 (size_relation hp r).1
    (split_room h r) (fun _ hA => template_shape hA) (compressed_density h r) (shifted_gap h)

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.template_law
#print axioms Green51SharpMixedMenus.smaller_sumset
