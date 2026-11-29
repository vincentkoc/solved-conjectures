import Green51DestroyOneSum

/-! # A single input with a cheap deletion on every eligible affine flat -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Module
open scoped Classical Pointwise
namespace Green51DeletionMenus

theorem worst_input {n k b : ℕ} (hk : k ≤ 2^n) (hb : b<n) :
    ∃ A : Finset (Cube n), A.card=k ∧ ∀ S : AffineSubspace (ZMod 2) (Cube n),
      (S:Set (Cube n)).Nonempty → n ≤ finrank (ZMod 2) S.direction+b →
      ∃ z∈S,z ≠ 0 ∧ (representatives A z).card ≤ capacity n k b := by
  classical
  let v := capacity n k b
  have no : ¬guarantees n k b (v+1) := fun h => Nat.not_succ_le_self v ((iff_le hk).mp h)
  by_contra! fails
  apply no
  intro A size
  obtain ⟨S,live,dim,rich⟩ := fails A size
  obtain ⟨y,hy,ny⟩ := flat_nonzero hb S dim
  have high : v < A.card := (rich y hy ny).trans_le (card_filter_le ..)
  refine ⟨S,live,dim,fun z hz => ?_⟩
  by_cases nz : z=0
  · subst z
    simpa [representatives] using high
  · exact rich z hz nz

theorem erase_for_flat {n : ℕ} (A : Finset (Cube n)) {v : ℕ}
    (S : AffineSubspace (ZMod 2) (Cube n))
    (rare : ∃ z∈S,z ≠ 0 ∧ (representatives A z).card ≤ v) :
    ∃ E ⊆ A,E.card ≤ v/2 ∧ ∃ z∈S,z ∉ (A\E)+(A\E) := by
  classical
  obtain ⟨z,hz,nz,small⟩ := rare
  obtain ⟨B,sub,cost,gone⟩ := Green51DeletionPolicy.destroy_direction A z nz
  have undo : A\(A\B)=B := by
    ext x
    simp only [mem_sdiff]
    constructor
    · tauto
    · intro hx
      exact ⟨sub hx,fun h => h.2 hx⟩
  exact ⟨A\B,sdiff_subset,by omega,z,hz,by simpa only [undo] using gone⟩

end Green51DeletionMenus

#print axioms Green51DeletionMenus.worst_input
#print axioms Green51DeletionMenus.erase_for_flat
