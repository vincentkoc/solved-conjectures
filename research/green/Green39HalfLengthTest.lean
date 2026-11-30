import Green39AdaptiveProgressionThreshold

/-! # Half-length test intervals and rounding the difference between two windows -/

open Finset Filter Topology Real Green39PrimeAffineThreshold Green39GapWindowScale
open Green39PrimeDirectionTails Green39ProgressionBudgetRegimes Green39PrimeGapIntensity

namespace Green39HalfLengthTest

def half (k : ℕ) := k/2+2

theorem cost {k : ℕ} (kp : 0 < k) :
    1/2 ≤ density 1 k*((half k-1:ℕ):ℝ) := by
  have pos : (0:ℝ) < k := by exact_mod_cast kp
  have lower : (k:ℝ) ≤ 2*((half k-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(half k-1) by dsimp [half];omega)
  have wide : (0:ℝ) ≤ ((half k-1:ℕ):ℝ) := by positivity
  have adj : (1:ℝ) ≤ 1+1/(Green39DirectionScale.cutoff k:ℝ) := le_add_of_nonneg_right (by positivity)
  unfold density
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ pos).mpr
  nlinarith only [lower,mul_le_mul_of_nonneg_right adj wide]

theorem budget {c b : ℝ} {R : ℕ} (gap : c-(R:ℝ)/2 < b) :
    ∀ᶠ p : Prime in atTop, half (K p) ≤ K p ∧
      width 1 c p ≤ width 1 b p+R*(K p-half (K p)) := by
  have margin : 0 < b+(R:ℝ)/2-c := by linarith only [gap]
  have top := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top).const_mul_atTop margin
  filter_upwards [top.eventually_ge_atTop (1+2*(R:ℝ)),sample_top.eventually_ge_atTop (4:ℕ),
    sample_top.eventually ((growing 1 c).eventually_ge_atTop (0:ℝ))] with p big four lev
  let k := K p
  have small : half k ≤ k := by dsimp [half,k];omega
  refine ⟨small,?_⟩
  have loss : (k:ℝ)/2-2 ≤ ((k-half k:ℕ):ℝ) := by
    have h : k ≤ 2*(k-half k)+4 := by dsimp [half] at small ⊢;omega
    have hh : (k:ℝ) ≤ 2*((k-half k:ℕ):ℝ)+4 := by exact_mod_cast h
    linarith only [hh]
  have lc : (width 1 c p:ℝ) ≤ (k:ℝ)*level 1 c k := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) lev)
  have lb := Nat.lt_floor_add_one ((k:ℝ)*level 1 b k)
  change (k:ℝ)*level 1 b k < (width 1 b p:ℝ)+1 at lb
  change 1+2*(R:ℝ) ≤ (b+(R:ℝ)/2-c)*(k:ℝ) at big
  have before := mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg R)
  dsimp [level] at lc lb
  change width 1 c p ≤ width 1 b p+R*(k-half k)
  exact_mod_cast (show (width 1 c p:ℝ) ≤ (width 1 b p:ℝ)+(R:ℝ)*((k-half k:ℕ):ℝ) by nlinarith only [lc,lb,big,before])

#print axioms cost
#print axioms budget

end Green39HalfLengthTest
