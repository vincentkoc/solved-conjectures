import Green39PrimeInverseProgression
import Green39CyclicEndCatalogue
import Green39NearPeriodAddition

/-! # Nearby progression steps occur as differences of a dense subset -/

open Finset Green39ProgressionErosion Green39TemplateLossProfile Green39NearPeriodAddition
open scoped Classical Pointwise

namespace Green39DenseStepDifferences

theorem intersect {p : ℕ} (B : Finset (ZMod p)) {x d : ZMod p} {L j : ℕ}
    (inside : B ⊆ x +ᵥ interval d L) (room : L+j < 2*B.card) :
    ∃ y ∈ B, j • d+y ∈ B := by
  let v := j • d
  have join : B ∪ (v +ᵥ B) ⊆ x +ᵥ interval d (L+j) := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp (inside h)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_vadd_finset.mpr ⟨i • d,mem_image.mpr ⟨i,mem_range.mpr (by have := mem_range.mp hi; omega),rfl⟩,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := mem_vadd_finset.mp h
      obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp (inside hb)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_vadd_finset.mpr ⟨(i+j) • d,mem_image.mpr ⟨i+j,mem_range.mpr (by have := mem_range.mp hi; omega),rfl⟩,
        by simp only [v,vadd_eq_add,add_nsmul]; abel⟩
  have vol : (B ∪ (v +ᵥ B)).card ≤ L+j := by
    have ub := card_le_card join
    rw [card_vadd_finset] at ub
    exact ub.trans (card_image_le.trans_eq (card_range _))
  have add := card_union_add_card_inter B (v +ᵥ B)
  rw [card_vadd_finset] at add
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (B ∩ (v +ᵥ B)).card by omega)
  obtain ⟨left,right⟩ := mem_inter.mp ha
  obtain ⟨y,hy,eq⟩ := mem_vadd_finset.mp right
  exact ⟨y,hy,by simpa only [← eq, v, vadd_eq_add] using left⟩

theorem negative {p : ℕ} (T : Finset (ZMod p)) (v : ZMod p) : defect T (-v) = defect T v := by
  have eq : v +ᵥ (T ∩ (-v +ᵥ T)) = T ∩ (v +ᵥ T) := by
    ext x
    obtain ⟨y,rfl⟩ : ∃ y : ZMod p, v +ᵥ y = x := ⟨x-v,by change v+(x-v)=x; abel⟩
    have move : y ∈ -v +ᵥ T ↔ v +ᵥ y ∈ T := by
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_vadd_finset.mp h
        simpa [add_vadd] using hz
      · intro h
        exact mem_vadd_finset.mpr ⟨v +ᵥ y,h,by simp⟩
    simp [move, and_comm]
  have c := congrArg card eq
  simp only [card_vadd_finset,card_inter_vadd] at c
  simp [defect,c]

theorem loss {p : ℕ} [NeZero p] {T B : Finset (ZMod p)} {x d : ZMod p} {L j E : ℕ}
    (inside : B ⊆ x +ᵥ interval d L) (room : L+j < 2*B.card) (small : B ⊆ near T E) :
    (ends T (j • d)).card ≤ 2*E := by
  obtain ⟨y,hy,hy'⟩ := intersect B inside room
  have a := (mem_filter.mp (small hy)).2
  have b := (mem_filter.mp (small hy')).2
  have e := triangle T (j • d+y) (-y)
  rw [add_neg_cancel_right,negative] at e
  rw [Green39CyclicEndCatalogue.ends_defect]
  omega

#print axioms intersect
#print axioms negative
#print axioms loss

end Green39DenseStepDifferences
