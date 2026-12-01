import Green91FairTranscriptBudget

/-! # Simultaneous score bounds over a fixed finite list of edge weightings -/

open Finset Green91FairTranscriptBudget
open scoped Classical

namespace Green91UniformTranscriptTail

variable {E O I : Type*}

theorem avg_mono (T : Tree E O) {f g : List (E × Bool) → O → ℝ}
    (hfg : ∀ l o, f l o ≤ g l o) (h : List (E × Bool)) : avg T f h ≤ avg T g h := by
  induction T generalizing h with
  | leaf => exact hfg _ _
  | ask e no yes hn hy =>
    dsimp only [avg]
    exact div_le_div_of_nonneg_right (add_le_add (hn _) (hy _)) (by norm_num)

theorem avg_mul (T : Tree E O) (a : ℝ) (f : List (E × Bool) → O → ℝ)
    (h : List (E × Bool)) : avg T (fun l o => a * f l o) h = a * avg T f h := by
  induction T generalizing h with
  | leaf => rfl
  | ask e no yes hn hy =>
    simp only [avg,hn,hy]
    ring

theorem avg_sum (T : Tree E O) (s : Finset I) (f : I → List (E × Bool) → O → ℝ)
    (h : List (E × Bool)) : avg T (fun l o => ∑ i ∈ s, f i l o) h =
      ∑ i ∈ s, avg T (f i) h := by
  induction T generalizing h with
  | leaf => rfl
  | ask e no yes hn hy =>
    simp only [avg,hn,hy,← Finset.sum_div,Finset.sum_add_distrib]

noncomputable def flag (p : Prop) : ℝ := if p then 1 else 0

theorem union_tail (T : Tree E O) (s : Finset I) (c : I → E → ℝ)
    (hc : ∀ i ∈ s, ∀ e, |c i e| ≤ 2) (t b : ℝ) (ht : 0 ≤ t) :
    avg T (fun l _ => flag (∃ i ∈ s, b ≤ score (c i) l)) [] ≤
      s.card * Real.exp (2 * (depth T : ℝ) * t^2 - t*b) := by
  classical
  have hp (l : List (E × Bool)) (o : O) :
      flag (∃ i ∈ s, b ≤ score (c i) l) ≤
        Real.exp (-(t*b)) * ∑ i ∈ s, Real.exp (t * score (c i) l) := by
    unfold flag
    by_cases h : ∃ i ∈ s, b ≤ score (c i) l
    · rw [if_pos h]
      obtain ⟨i,hi,hb⟩ := h
      calc
        1 ≤ Real.exp (-(t*b)) * Real.exp (t*score (c i) l) := by
          rw [← Real.exp_add,Real.one_le_exp_iff]
          nlinarith only [mul_nonneg ht (sub_nonneg.2 hb)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun j => Real.exp (t*score (c j) l))
            (fun j _ => (Real.exp_pos _).le) hi) (Real.exp_pos _).le
    · rw [if_neg h]
      positivity
  refine (avg_mono T hp []).trans ?_
  rw [avg_mul,avg_sum]
  calc
    _ ≤ Real.exp (-(t*b)) * ∑ _i ∈ s, Real.exp (2*(depth T : ℝ)*t^2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Finset.sum_le_sum
      intro i hi
      simpa [score] using mgf T (c i) (hc i hi) t []
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [sub_eq_add_neg,Real.exp_add]
      ring

#print axioms union_tail

end Green91UniformTranscriptTail
