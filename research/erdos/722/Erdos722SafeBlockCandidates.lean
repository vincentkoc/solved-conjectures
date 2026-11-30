import Erdos722OutsideMarkedBlocks
import Erdos722MarkCountTailBounds

/-! With the outside marks fixed, all surviving compatible target blocks
face independent inside marks. The two bounds use the same exponential scale. -/
namespace Erdos722.UnavoidableOverlap
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

theorem few_inner_marks {T J : Finset X} (inc : J⊆T) {q δ : ℝ}
    (lo : 0≤q) (hi : q≤1) (pδ : 0≤δ) (hδ : δ≤1/2) (large : (1-δ)*T.card≤(J.card:ℝ)) :
    chance T q (fun P => ((P∩J).card:ℝ)≤(1-3*δ)*(q*T.card))≤Real.exp (-δ^2*(q*T.card)) := by
  unfold chance
  rw [average_restrict inc q (fun P => if (P.card:ℝ)≤(1-3*δ)*(q*T.card) then 1 else 0)]
  apply (lower_mark_tail J lo hi pδ _).trans
  apply Real.exp_le_exp.mpr
  have m := exp_lower_small pδ
  have neg : -δ+δ^2≤0 := by nlinarith [mul_nonneg pδ (by linarith : 0≤1-δ)]
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m lo) (Nat.cast_nonneg J.card)
  have h := mul_le_mul_of_nonpos_left large (mul_nonpos_of_nonneg_of_nonpos lo neg)
  have nn : 0≤q*T.card := mul_nonneg lo (Nat.cast_nonneg _)
  nlinarith only [e,h,mul_nonneg (pow_nonneg pδ 3) nn]

theorem many_inner_marks (T : Finset X) {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pδ : 0≤δ) (hδ : δ≤1/2) :
    chance T q (fun P => (1+3*δ)*(q*T.card)≤(P.card:ℝ))≤Real.exp (-δ^2*(q*T.card)) := by
  apply (upper_mark_tail T lo hi (show 0≤δ/2 by positivity) _).trans
  apply Real.exp_le_exp.mpr
  have m := exp_upper_small (show 0≤δ/2 by positivity) (show δ/2≤1/2 by linarith)
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m lo) (Nat.cast_nonneg T.card)
  linarith only [e]

theorem frozen_lower_bound {R : X → X → Prop} (T O : Finset X) (ind : compatible R T)
    {C : ℕ} (deg : ∀ y∈O,(T.filter fun x => R x y).card≤C)
    {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pδ : 0≤δ) (hδ : δ≤1/2) :
    chance T q (fun Q => ((O∪Q).card:ℝ)*C≤δ*T.card ∧
      (((isolated R (O∪Q))∩T).card:ℝ)≤(1-3*δ)*(q*T.card))≤Real.exp (-δ^2*(q*T.card)) := by
  by_cases small : (O.card:ℝ)*C≤δ*T.card
  · let J := safe R T O
    have h : (T.card:ℝ)≤(J.card:ℝ)+(O.card:ℝ)*C := by exact_mod_cast safe_card T O deg
    apply (chance_mono lo hi (Q:=fun Q => ((Q∩J).card:ℝ)≤(1-3*δ)*(q*T.card)) _).trans
      (few_inner_marks (show J⊆T from filter_subset ..) lo hi pδ hδ (by linarith))
    intro Q hQ hbad
    exact (by exact_mod_cast card_le_card (kept_marks (O:=O) hQ ind) : ((Q∩J).card:ℝ)≤_).trans hbad.2
  · apply le_trans _ (Real.exp_pos _).le
    rw [←average_const T q 0]
    apply average_mono lo hi
    intro Q _
    have ge : (O.card:ℝ)≤(O∪Q).card := by exact_mod_cast card_le_card (subset_union_left (s₂:=Q))
    have no : ¬((O∪Q).card:ℝ)*C≤δ*T.card := fun h => small ((mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg C)).trans h)
    simp [no]

theorem fixed_lower_tail {R : X → X → Prop} {V T : Finset X} (sub : T⊆V) (ind : compatible R T)
    {C : ℕ} (deg : ∀ y∈V,(T.filter fun x => R x y).card≤C)
    {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pδ : 0≤δ) (hδ : δ≤1/2) :
    chance V q (fun P => (P.card:ℝ)*C≤δ*T.card ∧
      ((isolated R P∩T).card:ℝ)≤(1-3*δ)*(q*T.card))≤Real.exp (-δ^2*(q*T.card)) := by
  unfold chance
  conv_lhs => rw [←sdiff_union_of_subset sub,average_union sdiff_disjoint]
  rw [←average_const (V\T) q (Real.exp _)]
  apply average_mono lo hi
  intro O ho
  exact frozen_lower_bound T O ind (fun y hy => deg y ((mem_sdiff.mp (ho hy)).1)) lo hi pδ hδ

theorem fixed_upper_tail {R : X → X → Prop} {V T : Finset X} (sub : T⊆V)
    {q δ : ℝ} (lo : 0≤q) (hi : q≤1) (pδ : 0≤δ) (hδ : δ≤1/2) :
    chance V q (fun P => (1+3*δ)*(q*T.card)≤((isolated R P∩T).card:ℝ))≤Real.exp (-δ^2*(q*T.card)) := by
  apply (chance_mono lo hi (Q:=fun P => (1+3*δ)*(q*T.card)≤((P∩T).card:ℝ)) _).trans
  · unfold chance
    rw [average_restrict sub q (fun P => if (1+3*δ)*(q*T.card)≤(P.card:ℝ) then 1 else 0)]
    exact many_inner_marks T lo hi pδ hδ
  · intro P _ h
    exact h.trans (by exact_mod_cast card_le_card (Finset.inter_subset_inter (show isolated R P⊆P from filter_subset ..) (Subset.rfl : T⊆T)))

#print axioms few_inner_marks
#print axioms many_inner_marks
#print axioms frozen_lower_bound
#print axioms fixed_lower_tail
#print axioms fixed_upper_tail
end
end Erdos722.UnavoidableOverlap
