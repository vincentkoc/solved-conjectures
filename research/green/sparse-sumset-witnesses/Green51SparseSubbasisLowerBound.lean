import Green51FaithfulSumLifts
import Green51AffineMultiplicityGuarantee

/-! # Counting pairs gives the dimension lower bound on any subbasis -/

open scoped Pointwise

open Finset Green50Downsets Green51QuotientLifts Module
open scoped Classical Pointwise
namespace Green51SparseExtraction

theorem necessary_size {n b : ℕ} (C : Finset (Cube n)) (S : AffineSubspace (ZMod 2) (Cube n))
    (live : (S:Set (Cube n)).Nonempty) (dim : n ≤ finrank (ZMod 2) S.direction+b)
    (cover : ∀ z∈S,z∈C+C) : 2^(n-b) ≤ C.card.choose 2+1 := by
  classical
  obtain ⟨x,hx⟩ := live
  let pt : S := ⟨x,hx⟩
  letI : Nonempty S := ⟨pt⟩
  have eq : (S:Set (Cube n)).toFinset.card=2^finrank (ZMod 2) S.direction := by
    rw [Set.toFinset_card]
    change Fintype.card S=_
    rw [←Fintype.card_congr (Equiv.vaddConst pt : S.direction ≃ S),
      Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
  have inc : (S:Set (Cube n)).toFinset ⊆ C+C := fun z hz => cover z (Set.mem_toFinset.mp hz)
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show n-b ≤ finrank (ZMod 2) S.direction by omega)).trans
    (eq ▸ (card_le_card inc).trans (binary_pair_bound C))

end Green51SparseExtraction

#print axioms Green51SparseExtraction.necessary_size
