import Green95CarryPathBudgets

/-! Digit paths with prescribed weak triangular constraints and their exact cardinalities. -/

open Finset Green95CarryPathBudgets

namespace Green95CarryWordEnumeration

theorem reflect_invol {g i : ℕ} (hi : i < g) (b : Bool) :
    reflect g b (reflect g b i) = i := by
  cases b <;> simp [reflect]
  omega

def suffixes (g : ℕ) : List Bool → ℕ → Finset (List ℕ)
  | [], _ => {[]}
  | b :: bs, i => (range (g-reflect g b i)).biUnion fun j =>
      (suffixes g bs (reflect g b j)).image (List.cons (reflect g b j))

theorem card_suffixes (g : ℕ) (bs : List Bool) (i : ℕ) :
    (suffixes g bs i).card = ways g bs i := by
  induction bs generalizing i with
  | nil => simp [suffixes, ways]
  | cons b bs ih =>
    unfold suffixes ways
    rw [card_biUnion]
    · apply sum_congr rfl
      intro j _
      rw [card_image_of_injective _ List.cons_injective, ih]
    · intro j hj k hk hne
      refine disjoint_left.mpr ?_
      intro t ht₁ ht₂
      obtain ⟨x, _, rfl⟩ := mem_image.mp ht₁
      obtain ⟨y, _, he⟩ := mem_image.mp ht₂
      have heq := (List.cons.inj he).1
      have hjg := lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le ..)
      have hkg := lt_of_lt_of_le (mem_range.mp hk) (Nat.sub_le ..)
      have h := congrArg (reflect g b) heq
      rw [reflect_invol hkg, reflect_invol hjg] at h
      exact hne h.symm

def Triangles (g : ℕ) : List Bool → ℕ → List ℕ → Prop
  | [], _, t => t = []
  | _ :: _, _, [] => False
  | b :: bs, i, j :: js => j < g ∧ reflect g b i + reflect g b j < g ∧ Triangles g bs j js

theorem mem_suffixes {g i : ℕ} (bs : List Bool) (t : List ℕ) :
    t ∈ suffixes g bs i ↔ Triangles g bs i t := by
  induction bs generalizing i t with
  | nil => simp [suffixes, Triangles]
  | cons b bs ih =>
    cases t with
    | nil => simp [suffixes, Triangles]
    | cons j js =>
      constructor
      · intro h
        obtain ⟨v, hv, ht⟩ := mem_biUnion.mp h
        obtain ⟨w, hw, he⟩ := mem_image.mp ht
        have hv' := mem_range.mp hv
        have hvg : v < g := by omega
        obtain ⟨he₁, he₂⟩ := List.cons.inj he
        subst j
        subst js
        exact ⟨reflect_lt hvg b, by rw [reflect_invol hvg]; omega, (ih _).mp hw⟩
      · rintro ⟨hj, he, ht⟩
        apply mem_biUnion.mpr
        refine ⟨reflect g b j, mem_range.mpr (by omega), mem_image.mpr ?_⟩
        rw [reflect_invol hj]
        exact ⟨js, (ih _).mpr ht, rfl⟩

def words (g : ℕ) (bs : List Bool) : Finset (List ℕ) :=
  (range g).biUnion fun i => (suffixes g bs i).image (List.cons i)

theorem card_words (g : ℕ) (bs : List Bool) :
    (words g bs).card = ∑ i ∈ range g, ways g bs i := by
  unfold words
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [card_image_of_injective _ List.cons_injective, card_suffixes]
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro t ht hs
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    obtain ⟨y, _, he⟩ := mem_image.mp hs
    exact h (List.cons.inj he).1.symm

end Green95CarryWordEnumeration
