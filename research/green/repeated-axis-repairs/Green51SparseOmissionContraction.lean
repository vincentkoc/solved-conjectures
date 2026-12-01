import Green51MeanUncoveredDirections
import Green51TranslatedAxisAugmentation

/-! # A uniform contraction of the remaining allowed sums -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51RepeatedAxes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

def holes (D W : Finset (K × K)) := Dᶜ \ (W+W)

theorem contract (D W : Finset (K × K)) (zero : 0 ∉ D) (safe : Disjoint (W+W) D)
    (i : ℕ) (cost : W.card ≤ 2*i*Fintype.card K) :
    ∃ C : Finset (K × K),W ⊆ C ∧ C.card ≤ 2*(i+1)*Fintype.card K ∧ Disjoint (C+C) D ∧
      (holes D C).card * Fintype.card K ≤ 4*(i+1)*D.card*(holes D W).card := by
  classical
  let q := Fintype.card K
  let U := holes D W
  obtain ⟨s,sl⟩ := choose_light U (badSlopes D) (4*D.card) (fun z _ => bad_card D z)
  obtain ⟨w,mv⟩ := choose_light U (badMoves D W s) (2*D.card*W.card) (fun z _ => moves_bound D W s z)
  let C := augment D W s w
  let E := U.filter fun z => s ∈ badSlopes D z
  let F := U.filter fun z => w ∈ badMoves D W s z
  have incl : holes D C ⊆ E ∪ F := by
    intro x hx
    obtain ⟨xd,xc⟩ := mem_sdiff.mp hx
    have old : x ∈ U := mem_sdiff.mpr ⟨xd,fun hit => xc (add_subset_add
      (augment_bound D W s w).1 (augment_bound D W s w).1 hit)⟩
    by_cases slope : s ∈ badSlopes D x
    · exact mem_union_left _ (mem_filter.mpr ⟨old,slope⟩)
    · by_cases edge : w ∈ badMoves D W s x
      · exact mem_union_right _ (mem_filter.mpr ⟨old,edge⟩)
      · exact (xc (local_success D W zero (mem_compl.mp xd) slope edge)).elim
  have loss := (card_le_card incl).trans (card_union_le E F)
  obtain ⟨wc,cap⟩ := augment_bound D W s w
  refine ⟨C,wc,cap.trans ?_,augment_safe D W safe s w,?_⟩
  · calc _ ≤ 2*i*q + 2*q := Nat.add_le_add_right cost _
         _ = _ := by dsimp only [q];ring
  · change (holes D C).card*q ≤ 4*(i+1)*D.card*U.card
    suffices h : (holes D C).card*q*q ≤ 4*(i+1)*D.card*U.card*q from Nat.le_of_mul_le_mul_right h (Fintype.card_pos (α := K))
    change E.card*q ≤ 4*D.card*U.card at sl
    change F.card*Fintype.card (K × K) ≤ 2*D.card*W.card*U.card at mv
    rw [Fintype.card_prod] at mv
    have mb : F.card*(q*q) ≤ 2*D.card*(2*i*q)*U.card :=
      mv.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost))
    calc _ ≤ (E.card+F.card)*(q*q) := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ loss)
         _ = (E.card*q)*q + F.card*(q*q) := by ring
         _ ≤ (4*D.card*U.card)*q + (2*D.card*(2*i*q)*U.card) := Nat.add_le_add (Nat.mul_le_mul_right _ sl) mb
         _ = _ := by ring

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.contract
