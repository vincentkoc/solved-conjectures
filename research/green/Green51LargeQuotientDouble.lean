import Green51GreedyQuotient
import Green51SparsePairCount
import Green51QuotientBits
import Green51BCHPlateau

/-! # Doubles with large full quotients and largest affine flat of dimension two -/
open Finset Module Green51QuotientCover
open scoped Classical Pointwise
namespace Green51QuotientExamples
local notation "F" => ZMod 2

theorem image_bit_bound {n d m : ℕ} (D : Finset (Cube n)) (hm : 2 ≤ m)
    (count : D.card = (2^m).choose 2+1) (P : Cube n →ₗ[F] Cube d)
    (full : D.image P = univ) : d ≤ 2*m-2 := by
  have size : 2^d ≤ D.card := by
    have bound := card_image_le (s:=D) (f:=P)
    simpa [full,Cube,Fintype.card_pi] using bound
  have lt := (size.trans_eq count).trans_lt (pair_bits m hm).2
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
  omega

/-- At every ambient dimension, the sparse affine examples have a full linear
image within a logarithmic number of bits of their cardinality bound. -/
theorem sparse_witness (n : ℕ) (hn : 10 ≤ n) :
    ∃ A : Finset (Cube n), A.card = 2^((n+2)/4) ∧
      maxCosetDim F (Cube n) (↑(A+A) : Set (Cube n)) = 2 ∧
      (A+A).card = A.card.choose 2+1 ∧
      (∃ P : Cube n →ₗ[F] Cube (quotientBits n), (A+A).image P = univ) ∧
      ∀ d (P : Cube n →ₗ[F] Cube d), (A+A).image P = univ → d ≤ 2*((n+2)/4)-2 := by
  obtain ⟨A,size,avoid⟩ := Green51BCHCompression.affine_examples n (by omega)
  have large : 5 ≤ A.card := by
    rw [size]; exact (show 5≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have no : ¬ ∃ W : Submodule F (Cube n), finrank F W=3 ∧ ∀ w∈W,w∈A+A := by
    rintro ⟨W,rank,inside⟩
    have h := avoid W 0 (by simpa only [zero_vadd] using (show (W : Set (Cube n)) ⊆ ↑(A+A) from fun w hw => inside w hw))
    exact (by decide : ¬ 3≤2) (rank ▸ h)
  have card := count_double A large no
  have flat : maxCosetDim F (Cube n) (↑(A+A) : Set (Cube n)) = 2 := by
    obtain ⟨W,rank,inside⟩ := Green51SparseBounds.plane_of_three A (by omega)
    have lo := (Green51LocalFlats.le_iff_coset (by decide : 0<2) (↑(A+A) : Set (Cube n))).mpr
      ⟨W,0,rank,by simpa only [zero_vadd] using (show (W : Set (Cube n)) ⊆ ↑(A+A) from fun w hw => inside w hw)⟩
    apply le_antisymm _ lo
    by_contra! high
    obtain ⟨V,p,r,sub⟩ := (Green51LocalFlats.le_iff_coset (by decide : 0<3) _).mp high
    have h := avoid V p sub
    exact (by decide : ¬ 3≤2) (r ▸ h)
  have bit := pair_bits ((n+2)/4) (by omega)
  have count := card.trans (congrArg (fun k : ℕ => k.choose 2+1) size)
  have non : (A+A).Nonempty := card_pos.mp (by rw [card]; omega)
  exact ⟨A,size,flat,card,quotient_of_count _ (bits_fit n) non
    ((bits_budget n).trans (bit.1.trans_eq count.symm)),
    fun _ P h => image_bit_bound _ (by omega) count P h⟩

end Green51QuotientExamples
#print axioms Green51QuotientExamples.image_bit_bound
#print axioms Green51QuotientExamples.sparse_witness
