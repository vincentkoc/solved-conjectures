import Green39TruncatedConvolution

/-!
# Exact vacancy moments for uniformly sampled translate covers

The one-point and two-point counts come from excluding, respectively, one reflected template
and the union of two reflected templates.
-/

open Finset Green39TruncatedConvolution
open scoped Pointwise

namespace Green39VacancyMoments

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem missing (T A : Finset G) (x : G) :
    x ∉ A+T ↔ A ⊆ (x +ᵥ (-T))ᶜ := by
  constructor
  · intro h a ha
    rw [mem_compl]
    rintro e
    obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp e
    apply h
    exact mem_add.mpr ⟨x +ᵥ b, ha, -b, by simpa using hb, by simp [vadd_eq_add]⟩
  · rintro h hit
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hit
    apply (mem_compl.mp (h ha))
    exact mem_vadd_finset.mpr ⟨-b, by simpa, by simp [vadd_eq_add]⟩

omit [AddCommGroup G] in
private theorem count_sub (L : Finset G) (k : ℕ) :
    (∑ A ∈ (univ : Finset G).powersetCard k, if A ⊆ L then 1 else 0) = L.card.choose k := by
  classical
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext A; simp [and_comm]

private theorem hole_sum (T A : Finset G) :
    (A+T)ᶜ.card = ∑ x : G, if x∉A+T then 1 else 0 := by
  classical
  rw [← card_filter]
  congr 1;ext; simp

theorem first (T : Finset G) (k : ℕ) :
    (∑ A ∈ (univ : Finset G).powersetCard k, (A+T)ᶜ.card) =
      Fintype.card G * (Fintype.card G-T.card).choose k := by
  classical
  simp_rw [hole_sum T, missing]
  rw [sum_comm]
  simp only [count_sub, card_compl, card_vadd_finset, card_neg, sum_const, card_univ, smul_eq_mul]

private theorem joint (T : Finset G) (x y : G) (k : ℕ) :
    (∑ A ∈ (univ : Finset G).powersetCard k,
      (if x∉A+T then 1 else 0)*(if y∉A+T then 1 else 0)) =
      (Fintype.card G-((x +ᵥ (-T)) ∪ (y +ᵥ (-T))).card).choose k := by
  classical
  have term (A : Finset G) :
      (if x∉A+T then 1 else 0)*(if y∉A+T then 1 else 0) =
        (if A ⊆ ((x +ᵥ (-T)) ∪ (y +ᵥ (-T)))ᶜ then 1 else 0 : ℕ) := by
    simp only [missing]
    by_cases h : A ⊆ (x +ᵥ (-T))ᶜ <;> by_cases j : A ⊆ (y +ᵥ (-T))ᶜ <;> simp [subset_inter_iff,h,j]
  simp_rw [term]
  rw [count_sub, card_compl]

theorem second (T : Finset G) (fit : 2*T.card≤Fintype.card G) (k : ℕ) :
    (∑ A ∈ (univ : Finset G).powersetCard k, (A+T)ᶜ.card^2) =
      Fintype.card G * ∑ z : G, (Fintype.card G-2*T.card+T.addConvolution (-T) z).choose k := by
  classical
  let f := fun z => (Fintype.card G-2*T.card+T.addConvolution (-T) z).choose k
  have block (x y : G) :
      (Fintype.card G-((x +ᵥ (-T)) ∪ (y +ᵥ (-T))).card).choose k = f (-x+y) := by
    have cc := card_inter_add_card_union (x +ᵥ (-T)) (y +ᵥ (-T))
    simp only [card_vadd_finset, card_neg] at cc
    rw [card_vadd_inter_vadd, neg_neg, comm (-T) T] at cc
    unfold f;congr 1;omega
  have each (x : G) : (∑ y : G, f (-x+y)) = ∑ z : G, f z :=
    Equiv.sum_comp (Equiv.addLeft (-x)) f
  calc
    _ = ∑ A ∈ (univ : Finset G).powersetCard k, ∑ x : G, ∑ y : G,
        (if x∉A+T then 1 else 0)*(if y∉A+T then 1 else 0) := by
      apply sum_congr rfl;intro A _
      rw [hole_sum, pow_two, sum_mul]
      simp_rw [mul_sum]
    _ = ∑ x : G, ∑ y : G, f (-x+y) := by
      rw [sum_comm];apply sum_congr rfl;intro x _
      rw [sum_comm];apply sum_congr rfl;intro y _
      exact (joint T x y k).trans (block x y)
    _ = _ := by simp [each, f]

#print axioms first
#print axioms second

end Green39VacancyMoments
