import CurlingPrefixWordCounts

/-! Finite-horizon event probabilities are stable when a uniformly random symbol is prepended. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

open Finset

noncomputable def trace (L : List ℤ) (T : ℕ) : Fin T → ℕ := fun j => k (S L j.val)

noncomputable def eventWords (A : Finset ℤ) (n T : ℕ) (P : (Fin T → ℕ) → Prop) := by
  classical exact (words A n).filter fun L => P (trace L T)

noncomputable def eventProbability (A : Finset ℤ) (n T : ℕ) (P : (Fin T → ℕ) → Prop) : ℝ :=
  ((eventWords A n T P).card:ℝ)/(A.card:ℝ)^n

noncomputable def lifted (A : Finset ℤ) (n T : ℕ) (P : (Fin T → ℕ) → Prop) : Finset (List ℤ) :=
  (A ×ˢ eventWords A n T P).image fun z => z.1::z.2

theorem lifted_card (A : Finset ℤ) (n T : ℕ) (P : (Fin T → ℕ) → Prop) :
    (lifted A n T P).card = A.card*(eventWords A n T P).card := by
  have inj : Function.Injective (fun z : ℤ × List ℤ => z.1::z.2) := by
    rintro ⟨a,L⟩ ⟨b,K⟩ h
    simpa using h
  rw [lifted,card_image_of_injective _ inj,card_product]

theorem event_count_gap (A : Finset ℤ) (n T : ℕ) (P : (Fin T → ℕ) → Prop) :
    |((eventWords A (n+1) T P).card:ℝ) - A.card*((eventWords A n T P).card:ℝ)| ≤
      (vulnerable A (n+1) T).card := by
  classical
  let U := eventWords A (n+1) T P
  let V := lifted A n T P
  let B := vulnerable A (n+1) T
  have same {W : List ℤ} (safe : W ∉ B) : W ∈ U ↔ W ∈ V := by
    cases W with
    | nil => simp [U,V,eventWords,lifted,words]
    | cons a L =>
      have left : a::L ∈ U ↔ (a ∈ A ∧ L ∈ words A n) ∧ P (trace (a::L) T) := by
        simp [U,eventWords,words]
      have right : a::L ∈ V ↔ (a ∈ A ∧ L ∈ words A n) ∧ P (trace L T) := by
        simp [V,lifted,eventWords,and_assoc]
      rw [left,right]
      by_cases hw : a∈A ∧ L∈words A n
      · have h : agree T a L := by
          by_contra bad
          apply safe
          exact mem_filter.mpr ⟨by simpa [words] using hw, a,L,rfl,bad⟩
        have e : trace (a::L) T = trace L T := funext (fun j => h j.val j.isLt)
        rw [e]
      · simp [hw]
  have subU : U ⊆ V ∪ B := by
    intro W h
    by_cases b : W ∈ B
    · exact mem_union_right _ b
    · exact mem_union_left _ ((same b).mp h)
  have subV : V ⊆ U ∪ B := by
    intro W h
    by_cases b : W ∈ B
    · exact mem_union_right _ b
    · exact mem_union_left _ ((same b).mpr h)
  have u : (U.card:ℝ) ≤ V.card+B.card := by exact_mod_cast (card_le_card subU).trans (card_union_le ..)
  have v : (V.card:ℝ) ≤ U.card+B.card := by exact_mod_cast (card_le_card subV).trans (card_union_le ..)
  rw [←Nat.cast_mul,←lifted_card]
  change |(U.card:ℝ)-V.card| ≤ B.card
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms Arxiv.«0912.2382».PrefixLaws.lifted_card
#print axioms Arxiv.«0912.2382».PrefixLaws.event_count_gap

end Arxiv.«0912.2382».PrefixLaws
