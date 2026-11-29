import Erdos478WeightedGapAbsences

/-! # Two-sided conditional probabilities for prescribed factorial-gap signs -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

/-- Lower mass for a requested hit or absence. Outside the two broad classes
only the hit lower bound is used. -/
def signFloor (l : ℕ) (want : Bool) : ℝ :=
  if want then (if broad l ∧ 3<l then 2 else (l:ℝ))⁻¹
  else if broad l ∧ 3<l then (l:ℝ)⁻¹ else 0

theorem signFloor_bounds {l : ℕ} (hl : l.Prime) (b : Bool) : 0≤signFloor l b ∧ signFloor l b≤1 := by
  have one : (1:ℝ)≤l := by exact_mod_cast hl.one_le
  have pos : 0<(l:ℝ) := zero_lt_one.trans_le one
  cases b <;> by_cases h : broad l ∧ 3<l <;> simp [signFloor,h,inv_le_one_of_one_le₀ one,pos.le]
  norm_num

theorem weighted_sign (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]
    (s : Finset ℕ) {l : ℕ} (hl : l.Prime) (small : ∀ k∈s, 0<k ∧ k<l)
    (split : ∀ k∈insert l s, ((rationalGap k).map (algebraMap ℚ K)).Splits)
    (w : Aut K → ℝ) (nn : ∀ g, 0≤w g) (stable : ∀ (n : LowerKernel K s) g, w (n.val*g)=w g)
    (want : Bool) : signFloor l want*uniform (Aut K) w≤uniform (Aut K)
      (fun g => if decide (0<fixedGap K l g)=want then w g else 0) := by
  have pos : 0<(l:ℝ) := by exact_mod_cast hl.pos
  cases want
  · by_cases h : broad l ∧ 3<l
    · have m := weighted_absence K s hl h.1 h.2 small split w nn stable
      have eq : (fun g => if decide (0<fixedGap K l g)=false then w g else 0)=
          (fun g => if fixedGap K l g=0 then w g else 0) := by
        funext g
        by_cases hg : fixedGap K l g=0 <;> simp [hg,show 0<fixedGap K l g ↔ fixedGap K l g≠0 by omega]
      rw [eq]
      simp only [signFloor,Bool.false_eq_true,if_false,if_pos h,← div_eq_inv_mul]
      apply (div_le_iff₀ pos).mpr
      simpa only [mul_comm] using m
    · simp only [signFloor,Bool.false_eq_true,if_false,if_neg h,zero_mul]
      apply uniform_nonneg
      intro g
      split_ifs <;> simp [nn]
  · have m := weighted_hit K s hl small split w nn stable
    let f : ℝ := if broad l ∧ 3<l then 2 else l
    have fp : 0<f := by dsimp [f]; split_ifs <;> positivity
    have eq : (fun g => if decide (0<fixedGap K l g)=true then w g else 0)=
        (fun g => if 0<fixedGap K l g then w g else 0) := by simp only [decide_eq_true_eq]
    rw [eq]
    change f⁻¹*uniform (Aut K) w≤_
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ fp).mpr
    simpa only [mul_comm] using m

#print axioms signFloor
#print axioms signFloor_bounds
#print axioms weighted_sign
end
end Erdos478.CollisionPatterns
