import Green51EmpiricalMatchingMass

/-! # Limits of empirical atom means and their simultaneous concentration -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51PopularLayers Green51UniformSliceSpectrum Green51UniformSliceConcentration
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

def direction_tag (n : ℕ) : Cube n := fun _ => 1

theorem tag_nonzero {n : ℕ} (pos : 0<n) : direction_tag n≠0 := by
  intro h
  have eq : (1:ZMod 2)=0 := congrFun h ⟨0,pos⟩
  exact one_ne_zero eq

theorem binary_growth (d : ℕ→ℕ) (gd : Tendsto d atTop atTop) :
    Tendsto (fun k => (2:ℝ)^(d k)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp gd

theorem expected_atom (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop, s k≤2^(d k)) {lam : ℝ}
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) (j : ℕ) :
    Tendsto (fun k => empirical_mean (d k) (s k) j) atTop (𝓝 (lam^j/j.factorial*exp (-lam))) := by
  let a (k : ℕ) := direction_tag (d k)
  have live : ∀ᶠ k in atTop, s k≤2^(d k) ∧ a k≠0 := by
    filter_upwards [room,(tendsto_atTop.mp gd) 1] with k h p
    exact ⟨h,tag_nonzero p⟩
  have point := direction_probability d s a gd gs live mass j
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (binary_growth d gd)
  have pre : Tendsto (fun k => ((2^(d k)-1:ℕ):ℝ)/(2:ℝ)^(d k)) atTop (𝓝 1) := by
    have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub small
    rw [sub_zero] at lim
    apply lim.congr
    intro k
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_div,
      div_self (by positivity)]
  have extra : Tendsto (fun k => (if s k/2=j then (1:ℝ) else 0)/(2:ℝ)^(d k)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    · exact Eventually.of_forall fun k => by split_ifs <;> positivity
    · exact Eventually.of_forall fun k => div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
  have lim := (pre.mul point).add extra
  rw [one_mul,add_zero] at lim
  apply lim.congr'
  filter_upwards [live,(tendsto_atTop.mp gd) 2] with k hw big
  have large : 3≤Fintype.card (Cube (d k)) := by
    rw [show Fintype.card (Cube (d k))=2^(d k) by simp [Cube]]
    exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) big)
  exact (mean_comparison large hw.1 hw.2 j).symm

theorem uniform_atom_error {n s : ℕ} (A : Finset (Cube n)) (hA : A∈Ω n s) {τ : ℝ}
    (good : A∉full_failures n s τ) (j : ℕ) :
    |empirical_mass A j-empirical_mean n s j|≤2*τ/(2:ℝ)^n := by
  classical
  have all (h : ℕ) : |((Green51PopularGraphDimensions.popular A h).card:ℝ)-full_mean n s h|<τ :=
    lt_of_not_ge (fun bad => good (mem_filter.mpr ⟨hA,h,bad⟩))
  have mean : empirical_mean n s j=(full_mean n s (2*j)-full_mean n s (2*j+2))/(2:ℝ)^n := by
    unfold empirical_mean empirical_mass full_mean
    simp_rw [atom_layers]
    rw [←sum_div,sum_sub_distrib,←sub_div,div_div,div_div]
    rw [mul_comm ((2:ℝ)^n)]
  rw [mean,empirical_mass,atom_layers,←sub_div,abs_div,abs_of_pos (show (0:ℝ)<2^n by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have tri := abs_sub_le
    (((Green51PopularGraphDimensions.popular A (2*j)).card:ℝ)-full_mean n s (2*j)) 0
    (((Green51PopularGraphDimensions.popular A (2*j+2)).card:ℝ)-full_mean n s (2*j+2))
  simp only [sub_zero,zero_sub,abs_neg] at tri
  rw [show ((Green51PopularGraphDimensions.popular A (2*j)).card:ℝ)-
    (Green51PopularGraphDimensions.popular A (2*j+2)).card-(full_mean n s (2*j)-full_mean n s (2*j+2))=
    (((Green51PopularGraphDimensions.popular A (2*j)).card:ℝ)-full_mean n s (2*j))-
    (((Green51PopularGraphDimensions.popular A (2*j+2)).card:ℝ)-full_mean n s (2*j+2)) by ring]
  linarith only [tri,all (2*j),all (2*j+2)]

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.direction_tag
#print axioms Green51SlicePoissonHistogram.tag_nonzero
#print axioms Green51SlicePoissonHistogram.binary_growth
#print axioms Green51SlicePoissonHistogram.expected_atom
#print axioms Green51SlicePoissonHistogram.uniform_atom_error
