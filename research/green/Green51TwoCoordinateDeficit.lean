import Green51MatchingPrivateCharge

/-! # A deficit of two for a two-coordinate private alphabet -/

open Finset Green51CircuitMatching Green51SixBlocks
open scoped symmDiff
namespace Green51MatchingDeficits
variable {β : Type*} [DecidableEq β]

/-- Among three labels on the pairs of six sites, two disjoint pairs receive one label. -/
theorem repeated_colour {γ : Type*} [DecidableEq γ] (C : Finset γ) (three : C.card = 3)
    (f : Edge → γ) (range : ∀ e, f e ∈ C) :
    ∃ e j : Edge, e ≠ j ∧ Disjoint (endpoints e) (endpoints j) ∧ f e = f j := by
  classical
  by_contra! no
  let family (z : γ) := (univ.filter fun e => f e = z).image endpoints
  apply no_three C three family
  · intro z hz U h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact endpoints_card e
  · intro z hz U hu V hv dis
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    have ne : e ≠ j := by
      rintro rfl
      have h := disjoint_self.mp dis
      have sz := endpoints_card e
      simp [h] at sz
    exact no e j ne dis ((mem_filter.mp he).2.trans (mem_filter.mp hj).2.symm)
  · intro U hu
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hu).2
    obtain ⟨e,he⟩ := hit_pair a b ne
    exact mem_biUnion.mpr ⟨f e, range e, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩, he⟩⟩

theorem two_coordinate_loss (P : Finset β) (two : P.card = 2) (Q : Edge → Finset β)
    (sub : ∀ e, Q e ⊆ P) : ∃ M : Finset Edge, IsMatching M ∧ (bits Q M).card + 2 ≤ M.card := by
  classical
  by_contra! close
  have near (M : Finset Edge) (hm : IsMatching M) : M.card ≤ (bits Q M).card + 1 := by
    have h := close M hm
    omega
  have inside (M : Finset Edge) : bits Q M ⊆ P :=
    (bits_subset _ _).trans (biUnion_subset.mpr (fun e _ => sub e))
  have all (b : Fin 5) : bits Q (factor b) = P := by
    apply eq_of_subset_of_card_le (inside _)
    have h := near (factor b) (factor_eq b).2
    rw [(factor_eq b).1] at h
    omega
  have proper (e : Edge) : Q e ≠ P := by
    intro full
    let T := (factor e.1).erase e
    have mem := edge_mem_factor e
    have size : T.card = 2 := by rw [card_erase_of_mem mem, (factor_eq _).1]
    have restore : Q e ∆ bits Q T = P := by
      rw [← show bits Q (insert e T) = Q e ∆ bits Q T from fold_insert (notMem_erase e _)]
      simpa only [T, insert_erase mem] using all e.1
    have empty : bits Q T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have p : z ∈ P := inside T hz
      have both : z ∈ Q e ∆ bits Q T := restore ▸ p
      simpa [full, mem_symmDiff, hz,p] using both
    have k := near T (matching_mono (factor_eq e.1).2 (erase_subset _ _))
    simp [empty,size] at k
  let C := P.powerset.erase P
  have cardC : C.card = 3 := by simp [C, two]
  obtain ⟨e,j,ne,dis,same⟩ := repeated_colour C cardC Q
    (fun e => mem_erase.mpr ⟨proper e, mem_powerset.mpr (sub e)⟩)
  have matchingPair : IsMatching {e,j} := by
    intro a ha b hb diff
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact (diff rfl).elim | exact dis | exact dis.symm
  have h := near {e,j} matchingPair
  simp [bits,ne,same] at h

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.repeated_colour
#print axioms Green51MatchingDeficits.two_coordinate_loss
