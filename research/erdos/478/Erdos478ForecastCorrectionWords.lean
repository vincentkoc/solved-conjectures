import Erdos478TolerantForecastLists

/-! # Encoding a bounded number of forecast errors by a finite correction word -/

namespace Erdos478.CollisionPatterns
open Finset BinaryGap FirstCollision
open scoped Classical
noncomputable section

abbrev Correction (J M : ℕ) := Fin M → Fin (J+1)

def corrected {J M : ℕ} (P : Forecast) (v : Correction J M) : Forecast :=
  fun l hist => if ∃ i, (v i).val=l then !(P l hist) else P l hist

private theorem locations {J M : ℕ} (t : Finset ℕ) (size : t.card≤M) (inside : ∀ l∈t, l≤J) :
    ∃ v : Correction J M, ∀ l, 0<l → ((∃ i, (v i).val=l) ↔ l∈t) := by
  let e : t ≃ Fin t.card := Fintype.equivFinOfCardEq (by simp)
  let val (j : Fin t.card) : Fin (J+1) := ⟨(e.symm j).val,Nat.lt_succ_of_le (inside _ (e.symm j).prop)⟩
  let v (i : Fin M) : Fin (J+1) := if h : i.val<t.card then val ⟨i.val,h⟩ else 0
  refine ⟨v,fun l pos => ⟨?_,?_⟩⟩
  · rintro ⟨i,eq⟩
    by_cases h : i.val<t.card
    · simp only [v,dif_pos h,val] at eq
      rw [← eq]
      exact (e.symm _).prop
    · simp only [v,dif_neg h,Fin.val_zero] at eq
      omega
  · intro ht
    let j := e ⟨l,ht⟩
    refine ⟨⟨j.val,j.isLt.trans_le size⟩,?_⟩
    simp [v,j.isLt,val,j]

theorem repair_errors {J M : ℕ} (P : Forecast) (s : Finset ℕ) (x : ℕ → ℕ)
    (inside : ∀ l∈s, 0<l ∧ l≤J) (small : errors s P x≤M) :
    ∃ v : Correction J M, errors s (corrected P v) x=0 := by
  let t := s.filter (mistake P x)
  obtain ⟨v,hv⟩ := locations t small (fun l h => (inside l (mem_filter.mp h).1).2)
  refine ⟨v,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
  intro l hx
  obtain ⟨hl,err⟩ := mem_filter.mp hx
  have mark : (∃ i, (v i).val=l) ↔ mistake P x l := by simpa [t,hl] using hv l (inside l hl).1
  by_cases wrong : mistake P x l
  · have yes := mark.mpr wrong
    simp only [mistake,corrected,if_pos yes,Bool.not_not] at err
    simp only [mistake,err] at wrong
    simp at wrong
  · have no := mt mark.mp wrong
    exact wrong (by simpa only [mistake,corrected,if_neg no] using err)

/-- The correction records at most M positions and reads the original observed history. -/
theorem correction_cover {ι : Type*} {J M : ℕ} (P : ι → Forecast) {s : Finset ℕ}
    (inside : ∀ l∈s, 0<l ∧ l≤J) (p : ℕ) (h : withinErrors M P s p) :
    covered (fun z : ι × Correction J M => corrected (P z.1) z.2) s p := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨v,perfect⟩ := repair_errors (P i) s _ inside hi
  exact ⟨⟨i,v⟩,perfect⟩

#print axioms repair_errors
#print axioms correction_cover
end
end Erdos478.CollisionPatterns
