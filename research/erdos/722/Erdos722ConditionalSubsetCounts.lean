import Erdos722ProtectedSubsetRelabelling
import Erdos722RefinementBlockCounts

/-! # A conditional shadow count after the earlier block images are known -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X V : Type*} [DecidableEq X] [DecidableEq V]

/-- Multiplying the conditional count by the remaining shadow size gives its exact double count. -/
theorem protected_count {U A : Finset X} (ha : A⊆U) (E : Finset (Perm X))
    (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E))
    (T : Finset (Finset X)) :
    U.card.choose A.card*(E.filter fun g => A.map g.toEmbedding∈T).card =
      ∑ g∈E,((U.powersetCard A.card).filter fun B => B.map g.toEmbedding∈T).card := by
  classical
  let S := U.powersetCard A.card
  calc
    _ = ∑ _B∈S,(E.filter fun g => A.map g.toEmbedding∈T).card := by simp [S]
    _ = ∑ B∈S,(E.filter fun g => B.map g.toEmbedding∈T).card := by
      refine sum_congr rfl fun B hB => ?_
      exact equal_conditional_hits ha (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2.symm E stable T
    _ = ∑ B∈S,∑ g∈E,if B.map g.toEmbedding∈T then 1 else 0 := by simp
    _ = ∑ g∈E,∑ B∈S,if B.map g.toEmbedding∈T then 1 else 0 := sum_comm
    _ = _ := by simp [S]

/-- A conditional target hit costs the full available-set denominator even after any protected event. -/
theorem protected_target_bound [Fintype X] {U A : Finset X} (ha : A⊆U) (e : X ↪ V)
    {H : Finset (Finset V)} {t k : ℕ} (design : H.IsBlockDesign t k) (tk : t≤k)
    (size : A.card=k) (E : Finset (Perm X))
    (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E)) :
    (U.card-t).choose (k-t)*(E.filter fun g => A.map (g.toEmbedding.trans e)∈H).card≤E.card := by
  classical
  let T := ((univ : Finset (Finset X))).filter fun B => B.map e∈H
  let S := U.powersetCard k
  let count (g : Perm X) := (S.filter (fun B => B.map (g.toEmbedding.trans e)∈H)).card
  have cap (g : Perm X) : count g*k.choose t≤U.card.choose t := by
    let emb := g.toEmbedding.trans e
    let C := S.filter fun B => B.map emb∈H
    have sub : C.image (fun B => B.map emb)⊆H.filter (fun D => D⊆U.map emb) := by
      rintro _ hD
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
      obtain ⟨hs,hit⟩ := mem_filter.mp hB
      exact mem_filter.mpr ⟨hit,map_subset_map.mpr (mem_powersetCard.mp hs).1⟩
    have card := card_le_card sub
    rw [card_image_of_injective _ (map_injective emb)] at card
    have bd := (Nat.mul_le_mul_right (k.choose t) card).trans (target_capacity design (U.map emb))
    simpa only [card_map] using bd
  have sumBound := sum_le_sum (s:=E) (fun g _ => cap g)
  rw [←sum_mul] at sumBound
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sumBound
  have dbl := protected_count ha E stable T
  simp only [T,mem_filter,mem_univ,true_and,map_map,size] at dbl
  have kt : k≤U.card := size ▸ card_le_card ha
  have pos := Nat.choose_pos (tk.trans kt)
  apply Nat.le_of_mul_le_mul_right (c:=U.card.choose t) _ pos
  calc
    _ = (U.card.choose k*(E.filter fun g => A.map (g.toEmbedding.trans e)∈H).card)*k.choose t := by
      have id := Nat.choose_mul (n:=U.card) tk
      calc _ = (U.card.choose t*(U.card-t).choose (k-t))*
                 (E.filter fun g => A.map (g.toEmbedding.trans e)∈H).card := by ring
           _ = _ := by rw [←id];ring
    _ = (∑ g∈E,count g)*k.choose t := congrArg (fun v => v*k.choose t) dbl
    _ ≤ _ := sumBound

#print axioms protected_count
#print axioms protected_target_bound
end
end Erdos722.BlockRefinements
