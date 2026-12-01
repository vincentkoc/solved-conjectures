import Green94InfiniteGapLoss
import Green94DyadicGapUnion

/-! The dyadic gap charge is exact for one interval, including its limit translate. -/

open Set Filter Topology MeasureTheory Green94InfiniteGapLoss Green94DyadicGapUnion Green94DyadicGapEntropy

namespace Green94ExactDyadicSweep

theorem exact (u l a : ℝ) (ha : 0 < a) (hl : 0 ≤ l) :
    volume ((⋃ n, Ioc (u-shift a n) (u-shift a n+l)) ∪ Icc u (u+l)) =
      ENNReal.ofReal (cost a l+l) := by
  let s (n : ℕ) := u-shift a n
  have mono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    have h : 0 ≤ a*(1/2:ℝ)^n := by positivity
    dsimp [s,shift]
    rw [pow_succ]
    linarith only [h]
  have limit : Tendsto s atTop (𝓝 u) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=u)).sub (shift_limit a)
  have below (n : ℕ) : s n < u := by dsimp [s,shift]; exact sub_lt_self _ (by positivity)
  have inc (n : ℕ) : s (n+1)-s n=step a n := by dsimp [s,shift,step]; rw [pow_succ]; ring
  have h := total (l:=l) mono limit below
  simp only [inc] at h
  have he := ENNReal.ofReal_tsum_of_nonneg (f:=fun n => min l (step a n))
    (fun _ => le_min hl (by dsimp [step]; positivity)) (summable_cost ha.le hl)
  rw [← he] at h
  rw [ENNReal.ofReal_add (nonneg ha.le hl) hl]
  exact h

end Green94ExactDyadicSweep
