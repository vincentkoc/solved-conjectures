import Green43AlgebraicWindowWeight

/-! # Conversion of a quantitative Bertrand estimate to a strict dyadic window -/

namespace Green43AlgebraicDyadicWeights

open Finset Filter Real
open scoped Classical Topology

def integerBand (m : ℕ) := (Ioc m (2*m)).filter Nat.Prime

/-- Rounding the lower endpoint does not lose the top prime. For large m the
integer upper endpoint of the band is composite. -/
theorem in_window {x : ℝ} (hx : 3 ≤ x) {p : ℕ} (hp : p ∈ integerBand ⌊x⌋₊) :
    p.Prime ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2*x := by
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h
  have xm := Nat.floor_le (by linarith : 0 ≤ x)
  have low := (Nat.floor_lt (by linarith : 0 ≤ x)).mp lo
  have m : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have different : p ≠ 2*⌊x⌋₊ := by
    intro e
    rw [e, Nat.prime_mul_iff] at pr
    omega
  have strict : (p:ℝ) < 2*(⌊x⌋₊:ℝ) := by exact_mod_cast lt_of_le_of_ne hi different
  exact ⟨pr,low.le,by linarith⟩

/-- This input is supplied by the published quantitative Bertrand estimate. -/
def Population : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
  c*m ≤ (integerBand m).card * log m

theorem dyadic_weight (pop : Population) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
    c ≤ ∑ p ∈ integerBand ⌊x⌋₊, log p / p := by
  obtain ⟨c,cp,pop⟩ := pop
  refine ⟨c/2,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually pop,eventually_ge_atTop (3:ℝ)] with x hx hx3
  let m := ⌊x⌋₊
  have mp : 0 < m := Nat.floor_pos.mpr (by linarith)
  have mp' : 0 < (m : ℝ) := by exact_mod_cast mp
  calc
    _ ≤ ((integerBand m).card * log m) / (2*m) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ = ∑ _p ∈ integerBand m, log m / (2*m) := by simp [mul_div_assoc]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hb,pr⟩ := mem_filter.mp hp
      obtain ⟨hl,hh⟩ := mem_Ioc.mp hb
      have lp : 0 < (p:ℝ) := by exact_mod_cast pr.pos
      apply le_trans (div_le_div_of_nonneg_right (log_le_log mp' (show (m:ℝ) ≤ (p:ℝ) by exact_mod_cast hl.le)) (by positivity : 0 ≤ 2*(m:ℝ)))
      apply div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast pr.one_le)) lp
      exact_mod_cast hh

end Green43AlgebraicDyadicWeights

#print axioms Green43AlgebraicDyadicWeights.integerBand
#print axioms Green43AlgebraicDyadicWeights.in_window
#print axioms Green43AlgebraicDyadicWeights.Population
#print axioms Green43AlgebraicDyadicWeights.dyadic_weight
