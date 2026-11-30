import Green39SampledCentreMeanLimit

/-! # Changing one member of the sample and all of its translate images -/

open Finset Green39SampledCentreMaps
open scoped Classical Pointwise

namespace Green39SampledExchange

variable {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}

omit [Fintype G] [AddCommGroup G] in
theorem images_size (F : Fin c → G ≃ G) (A : Finset G) :
    (images F A).card ≤ c*A.card := by
  classical
  exact (card_biUnion_le).trans_eq (by simp)

omit [Fintype G] [AddCommGroup G] in
private theorem moving (F : Fin c → G ≃ G) (A B : Finset G) :
    images F A \ images F B ⊆ images F (A \ B) := by
  classical
  intro x hx
  obtain ⟨hA,hB⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hA
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  apply mem_biUnion.mpr
  exact ⟨i,hi,mem_map.mpr ⟨a,mem_sdiff.mpr ⟨ha,fun hb => hB (mem_biUnion.mpr
    ⟨i,hi,mem_map.mpr ⟨a,hb,rfl⟩⟩)⟩,rfl⟩⟩

omit [Fintype G] in
theorem changed_sums (F : Fin c → G ≃ G) (A B : Finset G) :
    ((A+images F A) \ (B+images F B)).card ≤ 2*c*A.card*(A \ B).card := by
  classical
  let U := A \ B
  let V := images F A \ images F B
  have sub : (A+images F A) \ (B+images F B) ⊆ (U+images F A) ∪ (A+V) := by
    intro x hx
    obtain ⟨hit,miss⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
    by_cases h : a∈B
    · exact mem_union_right _ (mem_add.mpr ⟨a,ha,b,mem_sdiff.mpr
        ⟨hb,fun j => miss (mem_add.mpr ⟨a,h,b,j,rfl⟩)⟩,rfl⟩)
    · exact mem_union_left _ (mem_add.mpr ⟨a,mem_sdiff.mpr ⟨ha,h⟩,b,hb,rfl⟩)
  have boundV : V.card ≤ c*U.card := (card_le_card (moving F A B)).trans (images_size F U)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ U.card*(c*A.card)+A.card*(c*U.card) := Nat.add_le_add
      ((card_add_le ..).trans (Nat.mul_le_mul_left _ (images_size F A)))
      ((card_add_le ..).trans (Nat.mul_le_mul_left _ boundV))
    _ = _ := by dsimp [U];ring

theorem hole_exchange (F : Fin c → G ≃ G) {A B : Finset G} (size : A.card=B.card)
    (one : (A \ B).card≤1) :
    |(((A+images F A)ᶜ.card:ℕ):ℝ)-((B+images F B)ᶜ.card:ℝ)| ≤ 2*c*A.card := by
  classical
  have other : (B \ A).card≤1 :=
    (card_sdiff_le_card_sdiff_iff.mpr size.symm.le).trans one
  have forward := (changed_sums F A B).trans (Nat.mul_le_mul_left _ one)
  have backward := (changed_sums F B A).trans (Nat.mul_le_mul_left _ other)
  simp only [mul_one,←size] at forward backward
  have hA := card_compl_add_card (A+images F A)
  have hB := card_compl_add_card (B+images F B)
  have hAB := card_sdiff_add_card_inter (A+images F A) (B+images F B)
  have hBA := card_sdiff_add_card_inter (B+images F B) (A+images F A)
  rw [inter_comm] at hBA
  have f : (A+images F A)ᶜ.card ≤ 2*c*A.card+(B+images F B)ᶜ.card := by omega
  have b : (B+images F B)ᶜ.card ≤ 2*c*A.card+(A+images F A)ᶜ.card := by omega
  have fr : ((A+images F A)ᶜ.card:ℝ) ≤ 2*c*A.card+((B+images F B)ᶜ.card:ℝ) := by exact_mod_cast f
  have br : ((B+images F B)ᶜ.card:ℝ) ≤ 2*c*A.card+((A+images F A)ᶜ.card:ℝ) := by exact_mod_cast b
  rw [abs_le]
  exact ⟨by linarith only [br], by linarith only [fr]⟩

#print axioms changed_sums
#print axioms hole_exchange

end Green39SampledExchange
