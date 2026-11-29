import Green51SumsetFibres
import Mathlib.Data.Finset.Powerset

/-! # Counting finite intersections on both sides -/

open scoped Pointwise

namespace Green51EventCounts
open Finset
open scoped Classical
variable {I O : Type*} [DecidableEq I] [DecidableEq O]

noncomputable def hits (D : Finset I) (ev : I → O → Prop) (x : O) : Finset I :=
  D.filter (fun i => ev i x)

noncomputable def total (D : Finset I) (Ω : Finset O) (ev : I → O → Prop) (j : ℕ) : ℕ :=
  ∑ T ∈ D.powersetCard j, (Ω.filter (fun x => ∀ i ∈ T, ev i x)).card

noncomputable def exceptional (D : Finset I) (Ω : Finset O) (ev : I → O → Prop) : ℕ :=
  (Ω.filter fun x => (hits D ev x).Nonempty).card

theorem total_by_point (D : Finset I) (Ω : Finset O) (ev : I → O → Prop) (j : ℕ) :
    total D Ω ev j = ∑ x ∈ Ω, (hits D ev x).card.choose j := by
  classical
  let pred (T : Finset I) (x : O) := ∀ i ∈ T, ev i x
  have subsets (x : O) : (D.powersetCard j).filter (fun T => pred T x)
      = (hits D ev x).powersetCard j := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,card⟩,all⟩
      exact ⟨fun i hi => mem_filter.mpr ⟨sub hi,all i hi⟩,card⟩
    · rintro ⟨sub,card⟩
      exact ⟨⟨fun i hi => (mem_filter.mp (sub hi)).1,card⟩,fun i hi => (mem_filter.mp (sub hi)).2⟩
  calc
    _ = ∑ T ∈ D.powersetCard j, ∑ x ∈ Ω, if pred T x then 1 else 0 := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter]
      simp [pred]
    _ = ∑ x ∈ Ω, ∑ T ∈ D.powersetCard j, if pred T x then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp [subsets]

theorem short_bonferroni (D : Finset I) (Ω : Finset O) (ev : I → O → Prop) :
    total D Ω ev 1 ≤ exceptional D Ω ev + total D Ω ev 2 ∧
    exceptional D Ω ev + total D Ω ev 2 ≤ total D Ω ev 1 + total D Ω ev 3 := by
  classical
  have one (k : ℕ) :
      k ≤ (if 0 < k then 1 else 0) + k.choose 2 ∧
      (if 0 < k then 1 else 0) + k.choose 2 ≤ k + k.choose 3 := by
    cases k with
    | zero => decide
    | succ k =>
      have e₂ := Nat.choose_succ_succ k 1
      have e₃ := Nat.choose_succ_succ k 2
      simp only [Nat.choose_one_right, Nat.reduceSucc] at e₂ e₃
      rw [if_pos (Nat.succ_pos _)]
      change k+1 ≤ 1+(k+1).choose 2 ∧ 1+(k+1).choose 2 ≤ k+1+(k+1).choose 3
      change (k+1).choose 2 = k + k.choose 2 at e₂
      change (k+1).choose 3 = k.choose 2 + k.choose 3 at e₃
      omega
  have event : exceptional D Ω ev = ∑ x ∈ Ω, if 0 < (hits D ev x).card then 1 else 0 := by
    unfold exceptional
    simp_rw [card_pos]
    rw [← sum_filter]
    simp
  simp only [total_by_point, Nat.choose_one_right, event, ← sum_add_distrib]
  exact ⟨sum_le_sum fun x _ => (one _).1, sum_le_sum fun x _ => (one _).2⟩

end Green51EventCounts

#print axioms Green51EventCounts.hits
#print axioms Green51EventCounts.total
#print axioms Green51EventCounts.exceptional
#print axioms Green51EventCounts.total_by_point
#print axioms Green51EventCounts.short_bonferroni
