import Green51SparsePrimitiveRows
import Green51CriticalPrimitiveSizes

/-! # Positive critical proportion of rows whose sumset root is unique up to translation -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Green51BoundaryPairs Green51PoissonRows Green51HyperplaneAsymptotic Finset Filter Real
open scoped Topology

theorem critical_irregular (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => ((irregularRows (Half n) (k n)).card:ℝ)/((volume n).choose (k n):ℝ)) atTop (𝓝 0) := by
  have vol := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp volume_grows
  have small := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).div_atTop vol
  apply squeeze_zero' _ _ small
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [critical_sizes k center,volume_grows.eventually_gt_atTop 16] with n good large
    have vp : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
    have den : 0<((volume n).choose (k n):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k n≤volume n)
    apply (div_le_div_iff₀ den vp).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast sparse_error (V:=Half n) (k n) large.le good.1 good.2.1 good.2.2

theorem critical_primitive (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => ((primitiveRows (Half n) (k n)).card:ℝ)/((volume n).choose (k n):ℝ))
      atTop (𝓝 (Real.exp (-t)*Real.exp (-Real.exp (-t)))) := by
  have h := (unique_critical k center).sub (critical_irregular k center)
  rw [sub_zero] at h
  apply h.congr
  intro n
  change _/_-_/_=_/_
  rw [←sub_div]
  congr 1
  have eq : ((primitiveRows (Half n) (k n)).card:ℝ)+(irregularRows (Half n) (k n)).card=(uniqueRows (Half n) (k n)).card := by
    exact_mod_cast regular_partition (V:=Half n) (k n)
  linarith

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.critical_irregular
#print axioms Green51OneHoleRoots.critical_primitive
