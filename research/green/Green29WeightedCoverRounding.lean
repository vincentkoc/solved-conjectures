import Mathlib

/-! Finite fractional covers can be rounded by repeatedly choosing a set
whose intersection with the uncovered points is at least its weighted mean. -/

namespace Green29WeightedCoverRounding

open Finset

variable {X J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]

/-- The labels of a finite family cover each point with at least this
fractional mass. -/
def Heavy (S : Finset X) (r : X → J → Prop) [DecidableRel r] (w : J → ℝ) (p : ℝ) : Prop :=
  ∀ x ∈ S, p ≤ ∑ j : J, if r x j then w j else 0

theorem one_step (S : Finset X) (r : X → J → Prop) [DecidableRel r] (w : J → ℝ)
    (wn : ∀ j, 0 ≤ w j) (ws : ∑ j, w j = 1) {p : ℝ} (cover : Heavy S r w p) :
    ∃ j, ((S.filter fun x => ¬r x j).card : ℝ) ≤ (S.card:ℝ)*(1-p) := by
  classical
  let size (j : J) := (S.filter fun x => r x j).card
  obtain ⟨j,_,mx⟩ := univ.exists_max_image size univ_nonempty
  have mass : (S.card:ℝ)*p ≤ ∑ i : J, (size i:ℝ)*w i := by
    calc
      _ = ∑ _ ∈ S, p := by simp
      _ ≤ ∑ x ∈ S, ∑ i : J, if r x i then w i else 0 := sum_le_sum cover
      _ = ∑ i : J, ∑ x ∈ S, if r x i then w i else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [←sum_filter]
        simp [size]
  have high : ∑ i : J, (size i:ℝ)*w i ≤ (size j:ℝ) := by
    calc
      _ ≤ ∑ i : J, (size j:ℝ)*w i := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast mx i hi) (wn i)
      _ = _ := by rw [←mul_sum,ws,mul_one]
  have parts := card_filter_add_card_filter_not (s := S) (fun x => r x j)
  have e : (size j:ℝ) + ((S.filter fun x => ¬r x j).card:ℝ) = S.card := by
    exact_mod_cast parts
  exact ⟨j,by linarith [mass.trans high]⟩

/-- After `m` choices at most the original cardinality times
`(1-p)^m` points are uncovered. -/
theorem many (S : Finset X) (r : X → J → Prop) [DecidableRel r] (w : J → ℝ)
    (wn : ∀ j, 0 ≤ w j) (ws : ∑ j, w j = 1) {p : ℝ} (hp : p ≤ 1)
    (cover : Heavy S r w p) (m : ℕ) :
    ∃ C : Finset J, C.card ≤ m ∧
      ((S.filter fun x => ∀ j ∈ C, ¬r x j).card : ℝ) ≤ (S.card:ℝ)*(1-p)^m := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨C,card,le⟩ := ih
    let T := S.filter fun x => ∀ j ∈ C, ¬r x j
    obtain ⟨j,best⟩ := one_step T r w wn ws (fun x hx => cover x (mem_filter.mp hx).1)
    have eq : S.filter (fun x => ∀ i ∈ insert j C, ¬r x i) =
        T.filter fun x => ¬r x j := by ext x; simp [T,and_assoc,and_left_comm,and_comm]
    refine ⟨insert j C,(card_insert_le _ _).trans (by omega),?_⟩
    rw [eq,pow_succ,←mul_assoc]
    exact best.trans (mul_le_mul_of_nonneg_right le (by linarith))

end Green29WeightedCoverRounding

#print axioms Green29WeightedCoverRounding.Heavy
#print axioms Green29WeightedCoverRounding.one_step
#print axioms Green29WeightedCoverRounding.many
