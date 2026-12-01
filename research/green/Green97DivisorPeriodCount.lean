import Green97RowTranslationSubgroup
import Green97TranslationFixedCount

/-! Disjoint translation slopes and the divisor counts of the stabilizer order. -/

namespace Green97DivisorPeriodCount

open Green97 Green97TranslationFibres Green97ToroidalBoardCount Green97CyclicTranslationCriterion
open Green97RowTranslationSubgroup Green97TranslationFixedCount

noncomputable section

open scoped Classical

def numberOfSlopes (m : ℕ) : ℕ := Nat.card {k : ZMod m // GoodSlope m k}

variable (d m : ℕ) [NeZero d] [NeZero m]

/-- The column shift over a prescribed row displacement is unique. -/
def slopePartition :
    {f : ZMod (d*m) → ZMod (d*m) // Board f ∧ m ∣ Nat.card (rowGroup f)} ≃
      (Σ k : ZMod m, {f : ZMod (d*m) → ZMod (d*m) // Board f ∧ Shift d m f k}) := by
  have ex (f : ZMod (d*m) → ZMod (d*m)) : m ∣ Nat.card (rowGroup f) ↔ ∃ k, Shift d m f k :=
    (mem_iff_order d m _).symm.trans (mem_iff_shift d m f)
  refine { toFun := fun f ↦ ⟨((ex f.val).mp f.property.2).choose,
               f.val, f.property.1, ((ex f.val).mp f.property.2).choose_spec⟩,
           invFun := fun p ↦ ⟨p.2.val, p.2.property.1, (ex p.2.val).mpr ⟨p.1, p.2.property.2⟩⟩,
           left_inv := fun _ ↦ rfl, right_inv := ?_ }
  rintro ⟨k, f⟩
  have hs := (ex f.val).mp ((ex f.val).mpr ⟨k, f.property.2⟩)
  have he : hs.choose = k := unique_slope d m f.val hs.choose_spec f.property.2
  apply Sigma.ext he
  apply (Subtype.heq_iff_coe_eq (fun u ↦ and_congr_right (fun _ : Board u ↦
    show Shift d m u hs.choose ↔ Shift d m u k by rw [he]))).mpr
  rfl

theorem order_divisible_count :
    restrictedCount (d*m) (fun f ↦ m ∣ Nat.card (rowGroup f)) =
      numberOfSlopes m * (numToroidalQueens d * m^d) := by
  rw [restrictedCount_eq, Nat.card_congr (slopePartition d m), Nat.card_sigma]
  calc
    _ = ∑ k : ZMod m, fixedCount d m k := by
      apply Finset.sum_congr rfl
      intro k _
      exact (restrictedCount_eq _ _).symm
    _ = _ := by
      simp_rw [fixedCount_formula]
      rw [← Finset.sum_filter]
      simp [numberOfSlopes, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem index_divides_step (S : AddSubgroup (ZMod (d*m))) :
    S.index ∣ d ↔ m ∣ Nat.card S := by
  constructor
  · rintro ⟨j, hj⟩
    apply (mem_iff_order d m S).mp
    have h := S.nsmul_mem (S.nsmul_index_mem (1 : ZMod (d*m))) j
    rw [← mul_nsmul, ← hj, Nat.smul_one_eq_cast] at h
    exact h
  · rintro ⟨t, ht⟩
    refine ⟨t, Nat.eq_of_mul_eq_mul_right (NeZero.pos m) ?_⟩
    calc
      d*m = S.index * Nat.card S := by rw [S.index_mul_card, Nat.card_zmod]
      _ = S.index * t * m := by rw [ht]; ac_rfl

end
end Green97DivisorPeriodCount
