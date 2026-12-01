import Green5NegativeOrbitProduct

/-! # Counting the vector-parametrized negative trace class with its central element -/

open scoped MatrixGroups
open Matrix Green5NegativeOrbitProduct

namespace Green5NegativeOrbitCardinality

variable {K : Type*} [Field K]

def imagePoint (t : K) (v : K × K) := negPoint t v.1 v.2

theorem image_neg (t : K) (v : K × K) : imagePoint t (-v) = imagePoint t v := by
  rcases v with ⟨x, y⟩
  apply Subtype.ext
  simp [imagePoint, negPoint, Green5UnipotentOrbits.point, Green5RegularTraceClasses.entry]

theorem image_eq (t : K) (ht : t ≠ 0) (v w : K × K) :
    imagePoint t v = imagePoint t w ↔ v = w ∨ v = -w := by
  constructor
  · rcases v with ⟨x, y⟩
    rcases w with ⟨a, b⟩
    intro h
    have hu := congrArg (fun g : SL(2, K) ↦ g 0 1) h
    have hl := congrArg (fun g : SL(2, K) ↦ g 1 0) h
    have hm := congrArg (fun g : SL(2, K) ↦ g 0 0) h
    change t * x ^ 2 = t * a ^ 2 at hu
    change -t * y ^ 2 = -t * b ^ 2 at hl
    change -1-t * x*y = -1-t * a*b at hm
    have hx := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ht hu)
    have hy := sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (neg_ne_zero.mpr ht) hl)
    have hxy : x * y = a * b := mul_left_cancel₀ ht (by linear_combination -hm)
    by_cases ha : a = 0
    · subst a
      simp at hx
      subst x
      rcases hy with rfl | rfl <;> simp
    rcases hx with rfl | rfl
    · exact Or.inl (Prod.ext rfl (mul_left_cancel₀ ha hxy))
    · have hv : y = -b := mul_left_cancel₀ ha (by linear_combination -hxy)
      exact Or.inr (Prod.ext rfl hv)
  · rintro (rfl|rfl)
    · rfl
    · exact image_neg t _

theorem neg_ne_self (h2 : (2:K) ≠ 0) {v : K × K} (hv : v ≠ 0) : -v ≠ v := by
  rintro h
  have h₁ : -v.1 = v.1 := congrArg Prod.fst h
  have h₂ : -v.2 = v.2 := congrArg Prod.snd h
  apply hv
  apply Prod.ext
  · apply (mul_eq_zero.mp (show (2:K) * v.1 = 0 by linear_combination -h₁)).resolve_left h2
  · apply (mul_eq_zero.mp (show (2:K) * v.2 = 0 by linear_combination -h₂)).resolve_left h2

theorem family_card [Fintype K] (h2 : (2:K) ≠ 0) (t : K) (ht : t ≠ 0) :
    2 * (family t).ncard = Fintype.card K ^ 2+1 := by
  classical
  let D := (Finset.univ : Finset (K × K)).erase 0
  let f := imagePoint t
  have fiber (g) (hg : g ∈ D.image f) : (D.filter (fun w ↦ f w = g)).card = 2 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
    have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
    have e : D.filter (fun w ↦ f w = f v) = {v, -v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, D, Finset.mem_erase,
        Finset.mem_univ, and_true, f, image_eq t ht]
      exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl|rfl <;> simpa using hv0, h⟩⟩
    rw [e, Finset.card_pair (Ne.symm (neg_ne_self h2 hv0))]
  have hh := Finset.card_eq_sum_card_image f D
  rw [Finset.sum_congr rfl fiber] at hh
  simp at hh
  have hc : D.card+1 = Fintype.card K ^ 2 := by
    simpa [D, Fintype.card_prod, pow_two] using
      (Finset.card_erase_add_one (s := (Finset.univ : Finset (K × K))) (Finset.mem_univ 0))
  have hn : f 0 ∉ D.image f := by
    rintro hm
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hm
    have hv0 := (Finset.mem_erase.mp hv).1
    have := (image_eq t ht v 0).mp he
    simp [hv0] at this
  have he : family t = (↑(insert (f 0) (D.image f)) : Set _) := by
    ext g
    change (∃ v, f v = g) ↔ g ∈ insert (f 0) (D.image f)
    constructor
    · rintro ⟨v, rfl⟩
      by_cases h : v = 0
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [D, h]))
    · intro h
      rcases Finset.mem_insert.mp h with h|h
      · exact ⟨0, h.symm⟩
      · obtain ⟨v, _, he⟩ := Finset.mem_image.mp h
        exact ⟨v, he⟩
  rw [he, Set.ncard_coe_finset, Finset.card_insert_of_notMem hn]
  omega

end Green5NegativeOrbitCardinality
