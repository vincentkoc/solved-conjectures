import Mathlib

/-! # Binary monomial readings and the dimension of their ground space -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset
open scoped Classical

abbrev Index (n b : ℕ) := {I : Finset (Fin n) // I.card ≤ b}

def cost (n b : ℕ) := ∑ j ∈ range (b+1), n.choose j

theorem card_index (n b : ℕ) : Fintype.card (Index n b) = cost n b := by
  let e : Index n b ≃ (j : Fin (b+1)) × {I : Finset (Fin n) // I.card = j.val} :=
    { toFun := fun s => ⟨⟨s.1.card,by have := s.2; omega⟩,s.1,rfl⟩
      invFun := fun x => ⟨x.2.1,by have := x.1.2; have := x.2.2; omega⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨j,hj⟩,I,eq⟩; change I.card = j at eq; subst j; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma,cost,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simpa using Fintype.card_finset_len (α:=Fin n) i.val

def reading {n b : ℕ} (x : Fin n → ZMod 2) (I : Index n b) : ZMod 2 :=
  if ∀ i ∈ I.val, x i = 1 then 1 else 0

def entry {n : ℕ} (x : Fin n → ZMod 2) : Option (Fin n) → ZMod 2
  | none => 1
  | some i => x i

def supportIndex {n r b : ℕ} (size : r ≤ b) (f : Fin r → Option (Fin n)) : Index n b := by
  let I : Finset (Fin n) := univ.filter fun j => ∃ i, f i = some j
  refine ⟨I,?_⟩
  have bound := card_le_card_of_injOn (s:=I) (t:=univ.image f) (@some (Fin n)) (by
    intro j hj; obtain ⟨i,eq⟩ := (mem_filter.mp hj).2; exact mem_image.mpr ⟨i,mem_univ _,eq⟩)
    (fun _ _ _ _ eq => Option.some_injective _ eq)
  exact bound.trans (card_image_le.trans (by simpa using size))

theorem product_reading {n r b : ℕ} (size : r ≤ b) (f : Fin r → Option (Fin n)) (x : Fin n → ZMod 2) :
    ∏ i, entry x (f i) = reading x (supportIndex size f) := by
  classical
  by_cases all : ∀ i, entry x (f i) = 1
  · have yes : ∀ j ∈ (supportIndex size f).val, x j = 1 := by
      intro j hj
      obtain ⟨i,eq⟩ := (mem_filter.mp hj).2
      simpa only [eq,entry] using all i
    rw [reading,if_pos yes]
    exact prod_eq_one fun i _ => all i
  · push_neg at all
    obtain ⟨i,ne⟩ := all
    cases h : f i with
    | none => simp [h,entry] at ne
    | some j =>
      have non : x j ≠ 1 := by simpa only [h,entry] using ne
      have zero : x j = 0 := (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) _ |>.resolve_right non
      have mem : j ∈ (supportIndex size f).val := mem_filter.mpr ⟨mem_univ _,i,h⟩
      rw [reading,if_neg (fun yes => non (yes j mem))]
      apply prod_eq_zero (mem_univ i)
      simp only [h,entry,zero]

end Green51PopularBlockers

#print axioms Green51PopularBlockers.Index
#print axioms Green51PopularBlockers.cost
#print axioms Green51PopularBlockers.card_index
#print axioms Green51PopularBlockers.reading
#print axioms Green51PopularBlockers.entry
#print axioms Green51PopularBlockers.supportIndex
#print axioms Green51PopularBlockers.product_reading
