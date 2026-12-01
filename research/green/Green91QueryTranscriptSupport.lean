import Green91FairTranscriptBudget

/-! # Distinct queried and positive edges in a transcript -/

open Finset Green91FairTranscriptBudget

namespace Green91QueryTranscriptSupport

variable {E : Type*} [DecidableEq E]

def queried (h : List (E × Bool)) : Finset E := (h.map Prod.fst).toFinset

def positive : List (E × Bool) → Finset E
  | [] => ∅
  | (e,b)::h => if b then insert e (positive h) else positive h

def valid (h : List (E × Bool)) := (h.map Prod.fst).Nodup

theorem positive_subset (h : List (E × Bool)) : positive h ⊆ queried h := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    obtain ⟨e,b⟩ := y
    cases b <;> simp only [positive,Bool.false_eq_true,if_false,if_true,queried,
      List.map_cons,List.toFinset_cons]
    · exact ih.trans (Finset.subset_insert _ _)
    · exact Finset.insert_subset_insert _ ih

theorem queried_card (h : List (E × Bool)) (hv : valid h) : (queried h).card = h.length := by
  simpa [queried,List.toFinset_card_of_nodup hv]

theorem score_set (h : List (E × Bool)) (hv : valid h) (c : E → ℝ) :
    score c h = ∑ e ∈ queried h, c e * (if e ∈ positive h then 1 else -1) := by
  induction h with
  | nil => simp [score,queried,positive]
  | cons y h ih =>
    obtain ⟨e,b⟩ := y
    obtain ⟨he,hv'⟩ := List.nodup_cons.1 hv
    have ho : e ∉ queried h := by simpa [queried] using he
    have hp : e ∉ positive h := Finset.notMem_mono (positive_subset h) ho
    have hs : queried ((e,b)::h) = insert e (queried h) := by simp [queried]
    have hb : score c ((e,b)::h) = c e * bit b + score c h := by rfl
    rw [hs,Finset.sum_insert ho,hb,ih hv']
    cases b with
    | false => simp [positive,bit,hp]
    | true =>
      simp only [positive,if_true,mem_insert_self,bit,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hxe : x ≠ e := by rintro rfl;exact ho hx
      simp [hxe]

#print axioms score_set
end Green91QueryTranscriptSupport
