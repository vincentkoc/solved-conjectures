import Green42BandedGramReduction

/-! A finite banded Gram matrix factors into columns supported on windows of
the same bandwidth, including singular matrices. -/

open Finset Green42BandedGramReduction
open scoped InnerProductSpace

namespace Green42BandedGramFactorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem partial_columns (v : ℕ → E) (N : ℕ) (band : ∀ i j, i+N ≤ j → ⟪v i,v j⟫_ℝ=0)
    (t : ℕ) : ∃ (c : ℕ → ℕ → ℝ) (w : ℕ → E),
      (∀ p<t, ∀ i, i<p ∨ p+N ≤ i → c p i=0) ∧
      (∀ i<t, w i=0) ∧ (∀ i j, i+N ≤ j → ⟪w i,w j⟫_ℝ=0) ∧
      ∀ i j, ⟪v i,v j⟫_ℝ = (∑ p ∈ range t,c p i*c p j)+⟪w i,w j⟫_ℝ := by
  induction t with
  | zero => exact ⟨0,v,by simp,by simp,band,by simp⟩
  | succ t ih =>
    obtain ⟨c,w,cols,old,wb,id⟩ := ih
    let d (p i : ℕ) := if p=t then component (w t) (w i) else c p i
    refine ⟨d,fun i => residual (w t) (w i),?_,?_,next_band old wb,?_⟩
    · intro p hp i hi
      by_cases h : p=t
      · subst p
        simpa [d] using pivot_column old wb hi
      · simpa [d,h] using cols p (by omega) i hi
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · change residual (w t) (w i)=0
        rw [old i h,residual_zero]
      · subst i
        exact drop_pivot _
    · intro i j
      rw [id i j,sum_range_succ]
      have ec : (∑ p ∈ range t, d p i*d p j)=(∑ p ∈ range t,c p i*c p j) := by
        apply sum_congr rfl
        intro p hp
        simp [d,Nat.ne_of_lt (mem_range.mp hp)]
      rw [ec,split (w t) (w i) (w j)]
      simp [d,add_assoc]

theorem factor (v : ℕ → E) (N L : ℕ)
    (band : ∀ i j, i+N ≤ j → ⟪v i,v j⟫_ℝ=0) :
    ∃ c : ℕ → ℕ → ℝ, (∀ p<L, ∀ i, i<p ∨ p+N ≤ i → c p i=0) ∧
      ∀ i<L, ∀ j<L, ⟪v i,v j⟫_ℝ=∑ p ∈ range L,c p i*c p j := by
  obtain ⟨c,w,hc,old,_,eq⟩ := partial_columns v N band L
  exact ⟨c,hc,fun i hi j _ => by simpa only [old i hi,inner_zero_left,add_zero] using eq i j⟩

end Green42BandedGramFactorization
