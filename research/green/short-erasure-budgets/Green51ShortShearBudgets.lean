import Green51ExactErasedShearImages
import Green51SaturatedSyndromeColumns

/-! # Exact physical budgets for the first three erased generators -/

open scoped Pointwise

open Green51FibreBalance Green51ShearErasureCodes
open scoped Classical

namespace Green51ShortErasureBudgets

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem all_short_budgets {m l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e n : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) :
    let S := survivorLabels m e v
    let s := S.card
    let independent := LinearIndependent F (fun j : S => j.val.1)
    0<s →
      (realizes m e n 0 z v ↔ independent ∧ s≤n) ∧
      (realizes m e n 1 z v ↔ independent ∧ s<n) ∧
      (realizes m e n 2 z v ↔ independent ∧ s≤n ∧ n+1≤2^(n-s)) ∧
      (realizes m e n 3 z v ↔ independent ∧ s≤n ∧ 2*n≤2^(n-s)) := by
  dsimp only
  intro positive
  simp only [field_feasible hm dim,no_erasure,one_erasure positive,two_erasures,three_erasures positive,true_and,and_self]

theorem empty_survivors {m l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e n d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) (empty : (survivorLabels m e v).card=0) :
    realizes m e n d z v := by
  apply (field_feasible hm dim e n d z v).mpr
  refine ⟨?_,?_⟩
  swap
  · rw [empty];exact empty_messages n d
  have h : survivorLabels m e v=∅ := Finset.card_eq_zero.mp empty
  haveI : IsEmpty (survivorLabels m e v) := ⟨fun i => (Finset.notMem_empty i.val) (h ▸ i.property)⟩
  exact linearIndependent_empty_type

theorem extend_budget {m l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e n : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) :
    realizes m e (n+1) 3 z v ↔ realizes m e n 2 z v := by
  let s := (survivorLabels m e v).card
  by_cases empty : s=0
  · exact iff_of_true (empty_survivors hm dim e _ _ z v empty) (empty_survivors hm dim e _ _ z v empty)
  have p : 0<(survivorLabels m e v).card := Nat.pos_of_ne_zero empty
  rw [(all_short_budgets hm dim e (n+1) z v p).2.2.2,(all_short_budgets hm dim e n z v p).2.2.1]
  apply and_congr_right
  intro _
  change (s≤n+1 ∧ 2*(n+1)≤2^(n+1-s)) ↔ (s≤n ∧ n+1≤2^(n-s))
  by_cases le : s≤n
  · rw [show n+1-s=n-s+1 by omega,pow_succ]
    omega
  · by_cases eq : s=n+1
    · rw [eq,Nat.sub_self,pow_zero]
      omega
    · omega

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.all_short_budgets
#print axioms Green51ShortErasureBudgets.empty_survivors
#print axioms Green51ShortErasureBudgets.extend_budget
