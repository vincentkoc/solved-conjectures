import Green51DestroyOneSum

/-! # Choosing an affine flat before or after arbitrary deletions -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Module
open scoped Classical Pointwise
namespace Green51DeletionPolicy

def preselected (n k b t : ℕ) : Prop := ∀ A : Finset (Cube n), A.card=k →
  ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
    n ≤ finrank (ZMod 2) S.direction+b ∧ ∀ B ⊆ A,(A\B).card ≤ t → ∀ z∈S,z ∈ B+B

def reselected (n k b t : ℕ) : Prop := ∀ A : Finset (Cube n), A.card=k →
  ∀ B ⊆ A,(A\B).card ≤ t → ∃ S : AffineSubspace (ZMod 2) (Cube n), (S:Set (Cube n)).Nonempty ∧
    n ≤ finrank (ZMod 2) S.direction+b ∧ ∀ z∈S,z ∈ B+B

theorem preselected_iff {n k b t : ℕ} (hk : k ≤ 2^n) (hb : b < n) :
    preselected n k b t ↔ 2*t < capacity n k b := by
  constructor
  · intro policy
    apply (iff_le hk).mp
    intro A size
    obtain ⟨S,live,dim,robust⟩ := policy A size
    have high (z : Cube n) (hz : z∈S) (nz : z≠0) : 2*t < (representatives A z).card :=
      (survive_nonzero A z nz t).mp (fun B inc cost => robust B inc cost z hz)
    obtain ⟨y,hy,ny⟩ := flat_nonzero hb S dim
    have big := (high y hy ny).trans_le (card_filter_le ..)
    refine ⟨S,live,dim,fun z hz => ?_⟩
    by_cases zero : z=0
    · subst z
      simpa [representatives] using big
    · exact high z hz zero
  · intro many A size
    obtain ⟨S,live,dim,rich⟩ := attained n k b A size
    refine ⟨S,live,dim,fun B inc cost z hz => ?_⟩
    apply (one_pair B z).mp
    have h := rich z hz
    have loss := deletion_loss A B z
    omega

theorem reselected_iff {n k b t : ℕ} (hk : k ≤ 2^n) :
    reselected n k b t ↔ 0 < capacity n (k-t) b := by
  constructor
  · intro policy
    apply (iff_le ((Nat.sub_le k t).trans hk)).mp
    intro B size
    obtain ⟨A,inc,_,card⟩ := exists_subsuperset_card_eq (subset_univ B) (show B.card ≤ k by omega)
      (by simpa [Cube] using hk)
    obtain ⟨S,live,dim,rich⟩ := policy A card B inc (by rw [card_sdiff_of_subset inc,card,size];omega)
    exact ⟨S,live,dim,fun z hz => (one_pair B z).mpr (rich z hz)⟩
  · intro many A size B inc cost
    rw [card_sdiff_of_subset inc] at cost
    have kB : k-t ≤ B.card := by omega
    obtain ⟨S,live,dim,rich⟩ := at_least ((iff_le ((Nat.sub_le k t).trans hk)).mpr many) B kB
    exact ⟨S,live,dim,fun z hz => (one_pair B z).mp (rich z hz)⟩

end Green51DeletionPolicy

#print axioms Green51DeletionPolicy.preselected
#print axioms Green51DeletionPolicy.reselected
#print axioms Green51DeletionPolicy.preselected_iff
#print axioms Green51DeletionPolicy.reselected_iff
