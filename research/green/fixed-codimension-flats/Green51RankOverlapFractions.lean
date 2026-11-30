import Green51BinaryGraphAvoidance
import Green51OverlapPowerInterpolation

/-! # Single-point avoidance probabilities at each rank -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles

noncomputable def clear (r : ℕ) : ℝ := 1-1/(2:ℝ)^r
noncomputable def ratio (r l : ℕ) : ℝ := 1+((2:ℝ)^l-1)/((2:ℝ)^r-1)^2

theorem codomain_power_pos {r : ℕ} (hr : 0< r) : 1<(2:ℝ)^r :=
  one_lt_pow₀ (by norm_num) (by omega)

theorem clear_pos {r : ℕ} (hr : 0< r) : 0< clear r := by
  unfold clear
  rw [sub_pos,div_lt_one (by positivity)]
  exact codomain_power_pos hr

theorem avoid_one {n r : ℕ} (f : Hom n r) :
    (((graph f)ᶜ.card:ℕ):ℝ)/(2:ℝ)^(n+r)=clear r := by
  rw [nodes_allowed,pow_add,clear]
  field_simp <;> ring

theorem avoid_two {n r : ℕ} (hr : 0< r) (f g : Hom n r) :
    (((graph f∪graph g)ᶜ.card:ℕ):ℝ)/(2:ℝ)^(n+r)=
      (clear r)^2*ratio r (r-finrank (ZMod 2) (f-g).range) := by
  let j := finrank (ZMod 2) (f-g).range
  have jn : j≤ n := (f-g).finrank_range_le.trans_eq (finrank_fin_fun ..)
  have jr : j≤ r := (Submodule.finrank_le (f-g).range).trans_eq (finrank_fin_fun ..)
  have reduce (m : ℕ) (cap : j≤ m) : (2:ℝ)^(m-j)=(2:ℝ)^m/(2:ℝ)^j := by
    apply (eq_div_iff (by positivity)).mpr
    rw [←pow_add,Nat.sub_add_cancel cap]
  rw [pair_allowed,clear,ratio]
  change ((2:ℝ)^(n+r)-2*(2:ℝ)^n+(2:ℝ)^(n-j))/_= _*(1+((2:ℝ)^(r-j)-1)/_)
  rw [reduce n jn,reduce r jr,pow_add]
  have nz : (2:ℝ)^r-1≠0 := (sub_pos.mpr (codomain_power_pos hr)).ne'
  field_simp <;> ring

theorem full_ratio (r : ℕ) : ratio r 0=1 := by simp [ratio]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.codomain_power_pos
#print axioms Green51FixedCodimensionFlats.clear_pos
#print axioms Green51FixedCodimensionFlats.avoid_one
#print axioms Green51FixedCodimensionFlats.avoid_two
#print axioms Green51FixedCodimensionFlats.full_ratio
