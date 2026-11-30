import Green87OrbitSizePartition

/-! Recover the exact subpartition predicate for a permutation fixing a
set of size k. Equal cycle lengths retain their full multiplicity. -/

namespace Green87InvariantSubpartitions

open Finset Equiv Green87InvariantOrbitBlocks Green87OrbitSizePartition

theorem submultiset_lift {α β : Type*} (f : α → β) (S : Finset α) (T : Multiset β)
    (sub : T ≤ S.val.map f) : ∃ U ⊆ S, U.val.map f = T := by
  classical
  have mem : T ∈ (S.val.map f).powersetCard T.card := Multiset.mem_powersetCard.mpr ⟨sub,rfl⟩
  rw [Multiset.powersetCard_map] at mem
  obtain ⟨v,hv,eq⟩ := Multiset.mem_map.mp mem
  have leS := (Multiset.mem_powersetCard.mp hv).1
  let U : Finset α := ⟨v,Multiset.nodup_of_le leS S.nodup⟩
  exact ⟨U,Finset.val_le_iff.mp leS,eq⟩

theorem fixes_iff {n k : ℕ} (σ : Perm (Fin n)) :
    Green87.FixesSet σ k ↔ ∃ T ≤ σ.partition.parts, T.sum=k := by
  rw [iff_subcollection,←parts]
  constructor
  · rintro ⟨F,hF,sz⟩
    exact ⟨F.val.map Finset.card,Multiset.map_le_map (Finset.val_le_iff.mpr hF),sz⟩
  · rintro ⟨T,ht,sz⟩
    obtain ⟨F,hF,rfl⟩ := submultiset_lift _ _ _ ht
    exact ⟨F,hF,sz⟩

end Green87InvariantSubpartitions

#print axioms Green87InvariantSubpartitions.submultiset_lift
#print axioms Green87InvariantSubpartitions.fixes_iff
