import Erdos478FixedSizeRestrictionMoments

/-! Count flags between two layers of a hereditary family. Each lower
layer contains at least the same fraction as every higher layer. -/
namespace Erdos478.IndexRestrictions
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

noncomputable def layer (V : Finset α) (P : Finset α → Prop) (j : ℕ) :=
  (powersetCard j V).filter P

theorem flag_count (V : Finset α) {i m : ℕ} (hm : m≤V.card) :
    (V.card.choose m)*(m.choose i)=(V.card.choose i)*((V.card-i).choose (V.card-m)) := by
  have swap (B A : Finset α) :
      B∈powersetCard m V ∧ A∈powersetCard i B ↔ B∈fixedSupersets V A m ∧ A∈powersetCard i V := by
    simp only [mem_powersetCard,fixedSupersets,mem_filter]
    exact ⟨fun ⟨⟨bv,bm⟩,ab,ak⟩ ↦ ⟨⟨⟨bv,bm⟩,ab⟩,ab.trans bv,ak⟩,
      fun ⟨⟨⟨bv,bm⟩,ab⟩,_,ak⟩ ↦ ⟨⟨bv,bm⟩,ab,ak⟩⟩
  have h := sum_comm' (f:=fun _ _ ↦ (1:ℕ)) swap
  simp only [←card_eq_sum_ones,card_powersetCard] at h
  have low (A : Finset α) (hA : A∈powersetCard i V) : (fixedSupersets V A m).card=(V.card-i).choose (V.card-m) := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hA
    rw [fixed_supersets_card sub hm,sz]
  rw [sum_const_nat (fun B hB ↦ congrArg (fun b : ℕ ↦ b.choose i) (mem_powersetCard.mp hB).2),sum_const_nat low] at h
  simpa only [card_powersetCard] using h

theorem hereditary_layer_count (V : Finset α) (P : Finset α → Prop)
    (down : ∀ {A B : Finset α},A⊆B → P B → P A) {i m : ℕ} (im : i≤m) (hm : m≤V.card) :
    (layer V P m).card*(V.card.choose i)≤(layer V P i).card*(V.card.choose m) := by
  let stems (A : Finset α) := (fixedSupersets V A m).filter P
  have swap (B A : Finset α) :
      B∈layer V P m ∧ A∈powersetCard i B ↔ B∈stems A ∧ A∈layer V P i := by
    simp only [layer,stems,fixedSupersets,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨⟨⟨bv,bm⟩,pb⟩,ab,ak⟩ ↦ ⟨⟨⟨⟨bv,bm⟩,ab⟩,pb⟩,⟨ab.trans bv,ak⟩,down ab pb⟩,
      fun ⟨⟨⟨⟨bv,bm⟩,ab⟩,pb⟩,⟨_,ak⟩,_⟩ ↦ ⟨⟨⟨bv,bm⟩,pb⟩,ab,ak⟩⟩
  have h := sum_comm' (f:=fun _ _ ↦ (1:ℕ)) swap
  simp only [←card_eq_sum_ones,card_powersetCard] at h
  rw [sum_const_nat (s:=layer V P m) (fun B hB ↦ congrArg (fun b : ℕ ↦ b.choose i) (mem_powersetCard.mp (mem_filter.mp hB).1).2)] at h
  have inc : (layer V P m).card*m.choose i≤(layer V P i).card*(V.card-i).choose (V.card-m) := by
    rw [h,←sum_const_nat (s:=layer V P i) (f:=fun _ ↦ (V.card-i).choose (V.card-m)) (fun _ _ ↦ rfl)]
    apply sum_le_sum
    intro A hA
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
    exact (card_le_card (filter_subset P (fixedSupersets V A m))).trans_eq ((fixed_supersets_card sub hm).trans (by rw [sz]))
  have mult := Nat.mul_le_mul_right (V.card.choose i) inc
  have eq := flag_count V (i:=i) hm
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos im)
  calc
    _ = (layer V P m).card*m.choose i*V.card.choose i := by ring
    _ ≤ _ := mult
    _ = ((layer V P i).card*(V.card.choose m))*m.choose i := by rw [mul_assoc,mul_comm ((V.card-i).choose (V.card-m)),←eq];ring

#print axioms layer
#print axioms flag_count
#print axioms hereditary_layer_count
end Erdos478.IndexRestrictions
