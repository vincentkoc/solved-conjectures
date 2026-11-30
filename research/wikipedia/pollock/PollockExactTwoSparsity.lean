import PollockOriginalResidues

/-! Sparsity of the exact two-sum set alongside its complete modular image. -/
namespace PollocksConjecture.LocalPairs

open Finset Filter

noncomputable def exactTwo (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter fun t => ∃ a b : ℕ, tetrahedral a+tetrahedral b=t

private theorem index_bound {a B : ℕ} (small : tetrahedral a < B^3) : a < 2*B := by
  by_contra! bad
  unfold tetrahedral at small
  have bound := (Nat.div_lt_iff_lt_mul (by decide : 0 < 6)).mp small
  have large := Nat.pow_le_pow_left bad 3
  nlinarith [Nat.zero_le (a^2)]

theorem exact_two_count (B : ℕ) : (exactTwo (B^3)).card ≤ 4*B^2 := by
  classical
  let A := range (2*B)
  have sub : exactTwo (B^3) ⊆ (A ×ˢ A).image (fun z => tetrahedral z.1+tetrahedral z.2) := by
    intro t ht
    obtain ⟨lo,a,b,rfl⟩ := mem_filter.mp ht
    have h := mem_range.mp lo
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_range.mpr (index_bound (a:=a) (by omega)),mem_range.mpr (index_bound (a:=b) (by omega))⟩,rfl⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_image_le
    (A ×ˢ A).card = _ := by simp [A,card_product]; ring

theorem local_global_gap (M t B : ℕ) (pos : 0 < M) :
    M ≤ 5^M.primeFactors.card*(tetraSeconds M t).card ∧
      (exactTwo (B^3)).card ≤ 4*B^2 :=
  ⟨original_residue_count M t pos,exact_two_count B⟩

#print axioms PollocksConjecture.LocalPairs.exact_two_count
#print axioms PollocksConjecture.LocalPairs.local_global_gap

end PollocksConjecture.LocalPairs
