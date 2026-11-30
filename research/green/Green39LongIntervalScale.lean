import Green39HalfLengthTest

/-! # Separating the half-length and long-length prime windows -/

open Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity Green39PrimeDirectionTails
open Green39GapWindowScale Green39ProgressionBudgetRegimes Green39HalfLengthTest

namespace Green39LongIntervalScale

theorem separate {c b ratio : ℝ} (one : 1 < ratio) (slack : 1+c-b < ratio) :
    ∀ᶠ p : Prime in atTop, ∀ L : ℕ, ratio*(K p:ℝ) ≤ L →
      half (K p) ≤ L ∧ width 1 c p+2*half (K p) ≤ width 1 b p+L := by
  have margin : 0 < ratio-(1+c-b) := by linarith only [slack]
  have top := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top).const_mul_atTop margin
  filter_upwards [top.eventually_ge_atTop (5:ℝ),sample_top.eventually_ge_atTop (4:ℕ),
    sample_top.eventually ((growing 1 c).eventually_ge_atTop (0:ℝ))] with p room four lev L large
  let k := K p
  have small : half k ≤ k := by dsimp [half,k];omega
  have doubled : 2*half k ≤ k+4 := by dsimp [half];omega
  have kr : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have size : k ≤ L := by exact_mod_cast (show (k:ℝ) ≤ L by nlinarith only [large,mul_nonneg (sub_nonneg.mpr one.le) kr])
  refine ⟨small.trans size,?_⟩
  have lc : (width 1 c p:ℝ) ≤ (k:ℝ)*level 1 c k := Nat.floor_le (mul_nonneg kr lev)
  have lb := Nat.lt_floor_add_one ((k:ℝ)*level 1 b k)
  change (k:ℝ)*level 1 b k < (width 1 b p:ℝ)+1 at lb
  change 5 ≤ (ratio-(1+c-b))*(k:ℝ) at room
  change ratio*(k:ℝ) ≤ L at large
  have dk : 2*(half k:ℝ) ≤ (k:ℝ)+4 := by exact_mod_cast doubled
  dsimp [level] at lc lb
  change width 1 c p+2*half k ≤ width 1 b p+L
  exact_mod_cast (show (width 1 c p:ℝ)+2*(half k:ℝ) ≤ (width 1 b p:ℝ)+L by nlinarith only [lc,lb,room,large,dk])

theorem offsets {ratio : ℝ} (long : 1+log 3072 < ratio) :
    ∃ b c : ℝ, b< -log 384 ∧ log 8 < c ∧ 1 < ratio ∧ 1+c-b < ratio := by
  have sum : log 3072=log 8+log 384 := by rw [←log_mul (by norm_num) (by norm_num)];norm_num
  have positive := log_pos (by norm_num : (1:ℝ) < 3072)
  let δ := (ratio-(1+log 3072))/3
  have pos : 0 < δ := by dsimp [δ];linarith only [long]
  refine ⟨-log 384-δ,log 8+δ,by linarith,by linarith,by linarith only [positive,long],?_⟩
  dsimp [δ]
  linarith only [sum,long]

#print axioms separate
#print axioms offsets

end Green39LongIntervalScale
