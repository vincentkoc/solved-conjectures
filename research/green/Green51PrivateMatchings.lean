import Green51SixPointMatchings
import Green51SixVertexPairs
import Green51TwoBitExpansion

/-! # A private-coordinate deficit for six vertices -/

open Finset Green51CircuitMatching
open scoped symmDiff
namespace Green51SixBlocks
variable {β : Type*} [DecidableEq β]

def IsMatching (M : Finset Edge) : Prop :=
  ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (endpoints i) (endpoints j)

def factor (b : Fin 5) : Finset Edge := univ.image (fun j : Fin 3 => (b, j))

theorem factor_eq : ∀ b : Fin 5, (factor b).card=3 ∧ IsMatching (factor b) := by
  unfold IsMatching
  decide +kernel

theorem matching_mono {M T : Finset Edge} (h : IsMatching M) (sub : T ⊆ M) : IsMatching T :=
  fun _ hi _ hj d => h _ (sub hi) _ (sub hj) d

theorem edge_mem_factor (e : Edge) : e ∈ factor e.1 :=
  mem_image.mpr ⟨e.2, mem_univ _, rfl⟩

private theorem private_subset (P : Finset β) (Q : Edge → Finset β) (sub : ∀ e, Q e ⊆ P)
    (T : Finset Edge) : bits Q T ⊆ P :=
  (bits_subset Q T).trans (biUnion_subset.mpr (fun i _ => sub i))

/-- Among at most three private coordinates, some vertex-disjoint family loses weight. -/
theorem private_deficit (P : Finset β) (Q : Edge → Finset β) (small : P.card ≤ 3)
    (sub : ∀ e, Q e ⊆ P) : ∃ M : Finset Edge, IsMatching M ∧ (bits Q M).card < M.card := by
  classical
  by_contra! expand
  have grow (M : Finset Edge) (hm : IsMatching M) : M.card ≤ (bits Q M).card := expand M hm
  have full (b : Fin 5) : bits Q (factor b) = P := by
    apply eq_of_subset_of_card_le (private_subset P Q sub _)
    exact small.trans ((factor_eq b).1 ▸ grow (factor b) (factor_eq b).2)
  have three : P.card = 3 := by
    have h := grow (factor 0) (factor_eq 0).2
    rw [full, (factor_eq 0).1] at h
    omega
  have singleton (e : Edge) : (Q e).card = 1 := by
    let M := factor e.1
    let T := M.erase e
    have mem : e ∈ M := edge_mem_factor e
    have ts : T.card=2 := by rw [card_erase_of_mem mem, (factor_eq _).1]
    have ht := grow T (matching_mono (factor_eq _).2 (erase_subset _ _))
    have whole : Q e ∆ bits Q T = P := by
      rw [← show bits Q (insert e T) = Q e ∆ bits Q T from fold_insert (notMem_erase e M)]
      exact (insert_erase mem) ▸ full e.1
    have split : Disjoint (Q e) (bits Q T) := by
      apply disjoint_left.mpr
      intro z hz hz'
      have incl : z ∈ Q e ∆ bits Q T := whole ▸ sub e hz
      simpa [mem_symmDiff, hz, hz'] using incl
    have budget := card_le_card (union_subset (sub e) (private_subset P Q sub T))
    rw [card_union_of_disjoint split, three] at budget
    have one := grow {e} (by simp [IsMatching])
    have exactOne : bits Q {e} = Q e := by
      change (({e} : Finset Edge).fold _ _ Q) = Q e
      rw [fold_singleton]
      simp
    rw [exactOne, card_singleton] at one
    omega
  let A (z : β) := (univ.filter fun e : Edge => Q e = {z}).image endpoints
  apply no_three P three A
  · intro z hz U hu
    obtain ⟨e, _, rfl⟩ := mem_image.mp hu
    exact endpoints_card e
  · intro z hz U hu V hv dl
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have ne : i ≠ j := by
      rintro rfl
      have h := disjoint_self.mp dl
      have c := endpoints_card i
      simp [h] at c
    have hm : IsMatching {i, j} := by
      intro a ha b hb diff
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact (diff rfl).elim | exact dl | exact dl.symm
    have h := grow {i, j} hm
    rw [card_pair ne] at h
    have qi := (mem_filter.mp hi).2
    have qj := (mem_filter.mp hj).2
    simp [bits, ne, qi, qj] at h
  · intro P' hp
    obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    obtain ⟨i, h⟩ := hit_pair a b ne
    obtain ⟨z, qz⟩ := card_eq_one.mp (singleton i)
    have hz : z ∈ P := sub i (qz ▸ mem_singleton_self z)
    exact mem_biUnion.mpr ⟨z, hz, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, qz⟩, h.trans eq.symm⟩⟩
end Green51SixBlocks
#print axioms Green51SixBlocks.IsMatching
#print axioms Green51SixBlocks.factor
#print axioms Green51SixBlocks.factor_eq
#print axioms Green51SixBlocks.matching_mono
#print axioms Green51SixBlocks.edge_mem_factor
#print axioms Green51SixBlocks.private_deficit
