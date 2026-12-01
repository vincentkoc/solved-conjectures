import Erdos722SmallAgreementCounts
import Erdos722BinaryFiveBlockEmbeddings

/-! The subfield orders and indices that can support large agreement
sets on the seventeen-point binary projective line. -/
namespace Erdos722.EmbeddingAgreements
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem binary_agreement_indices (E : Subfield K) (sk : Fintype.card K=16) (se : Nat.card E=4) :
    Nat.card (⊥ : Subfield K)=2 ∧ Nat.card (⊤ : Subfield K)=16 ∧
    fieldIndex (⊥ : Subfield K)=4 ∧ fieldIndex E=2 ∧ fieldIndex (⊤ : Subfield K)=1 ∧
    ∀ U : Subfield K,U=⊥ ∨ U=E ∨ U=⊤ := by
  have kn : Nat.card K=16 := by rwa [Nat.card_eq_fintype_card]
  have bp : Nat.card (⊥ : Subfield K)=2 := Subfield.card_bot K 2
  have tp : Nat.card (⊤ : Subfield K)=16 := (Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv).trans kn
  have index {U : Subfield K} {q d : ℕ} (size : Nat.card U=q) (base : 1<q) (pow : q^d=16) :
      fieldIndex U=d := by
    apply Nat.pow_right_injective base
    change q^fieldIndex U=q^d
    rw [pow,←size,←field_order U,kn]
  have ib := index bp (by decide) (show 2^4=16 by decide)
  have ie := index se (by decide) (show 4^2=16 by decide)
  have it := index tp (by decide) (show 16^1=16 by decide)
  refine ⟨bp,tp,ib,ie,it,fun U ↦ ?_⟩
  have inj {A B : Subfield K} (h : fieldIndex A=fieldIndex B) : A=B :=
    le_antisymm ((subfield_index_iff _ _).mpr (h ▸ dvd_rfl)) ((subfield_index_iff _ _).mpr (h ▸ dvd_rfl))
  have dv := (subfield_index_iff (⊥ : Subfield K) U).mp bot_le
  rw [ib] at dv
  have small := Nat.le_of_dvd (by decide : 0<4) dv
  have list : ∀ i : Fin 5,i.val∣4 → i.val=4 ∨ i.val=2 ∨ i.val=1 := by decide
  rcases list ⟨fieldIndex U,by omega⟩ dv with h|h|h
  · exact Or.inl (inj (h.trans ib.symm))
  · exact Or.inr (Or.inl (inj (h.trans ie.symm)))
  · exact Or.inr (Or.inr (inj (h.trans it.symm)))

#print axioms binary_agreement_indices
end Erdos722.EmbeddingAgreements
