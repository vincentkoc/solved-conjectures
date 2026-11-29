import Green51ShellEditReserve
import Green51CosetThreshold

/-! # The greatest universally guaranteed minimum over an affine flat -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers
open scoped Classical
namespace Green51AffineMultiplicity

def guarantees (n k b v : ℕ) : Prop :=
  ∀ A : Finset (Cube n), A.card = k →
    ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
      n ≤ Module.finrank (ZMod 2) S.direction+b ∧ ∀ z∈S, v ≤ (representatives A z).card

noncomputable def capacity (n k b : ℕ) : ℕ :=
  Nat.findGreatest (guarantees n k b) (2^n)

theorem zero (n k b : ℕ) : guarantees n k b 0 := by
  intro A _
  refine ⟨⊤,⟨0,by simp⟩,?_,fun _ _ => Nat.zero_le _⟩
  rw [AffineSubspace.direction_top,finrank_top]
  simp [Cube]

theorem attained (n k b : ℕ) : guarantees n k b (capacity n k b) :=
  Nat.findGreatest_spec (Nat.zero_le _) (zero n k b)

theorem bounded {n k b v : ℕ} (hk : k ≤ 2^n) (good : guarantees n k b v) : v ≤ 2^n := by
  obtain ⟨A,_,card⟩ := exists_subset_card_eq (s:=(univ:Finset (Cube n))) (by simpa [Cube] using hk)
  obtain ⟨S,⟨z,hz⟩,_,rich⟩ := good A card
  exact (rich z hz).trans (by simpa [Cube] using card_le_univ (representatives A z))

theorem iff_le {n k b v : ℕ} (hk : k ≤ 2^n) : guarantees n k b v ↔ v ≤ capacity n k b := by
  constructor
  · intro good
    exact Nat.le_findGreatest (bounded hk good) good
  · intro small A card
    obtain ⟨S,live,dim,rich⟩ := attained n k b A card
    exact ⟨S,live,dim,fun z hz => small.trans (rich z hz)⟩

theorem at_least {n k b v : ℕ} (good : guarantees n k b v) (A : Finset (Cube n)) (hk : k ≤ A.card) :
    ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
      n ≤ Module.finrank (ZMod 2) S.direction+b ∧ ∀ z∈S,v ≤ (representatives A z).card := by
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq hk
  obtain ⟨S,live,dim,rich⟩ := good B card
  refine ⟨S,live,dim,fun z hz => (rich z hz).trans (card_le_card ?_)⟩
  intro x hx
  exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.guarantees
#print axioms Green51AffineMultiplicity.capacity
#print axioms Green51AffineMultiplicity.zero
#print axioms Green51AffineMultiplicity.attained
#print axioms Green51AffineMultiplicity.bounded
#print axioms Green51AffineMultiplicity.iff_le
#print axioms Green51AffineMultiplicity.at_least
