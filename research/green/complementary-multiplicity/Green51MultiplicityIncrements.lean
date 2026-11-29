import Green51ComplementaryMultiplicities

/-! # Monotonicity and the two-representation bound for one added point -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers
open scoped Classical
namespace Green51AffineMultiplicity

theorem monotone_size {n b k l : ℕ} (kl : k ≤ l) (full : l ≤ 2^n) :
    capacity n k b ≤ capacity n l b := by
  apply (iff_le full).mp
  intro A size
  exact at_least (attained n k b) A (size ▸ kl)

theorem change_size {n b k l : ℕ} (kl : k ≤ l) (full : l ≤ 2^n) :
    capacity n l b ≤ capacity n k b+2*(l-k) := by
  have h : capacity n l b-2*(l-k) ≤ capacity n k b := by
    apply (iff_le (kl.trans full)).mp
    intro A size
    obtain ⟨B,inc,_,card⟩ := exists_subsuperset_card_eq (subset_univ A) (size ▸ kl) (by simpa [Cube] using full)
    obtain ⟨S,live,dim,rich⟩ := attained n l b B card
    refine ⟨S,live,dim,fun z hz => ?_⟩
    have cost := deletion_loss B A z
    rw [card_sdiff_of_subset inc,card,size] at cost
    have g := rich z hz
    omega
  omega

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.monotone_size
#print axioms Green51AffineMultiplicity.change_size
