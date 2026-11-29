import Erdos722BlockTransitiveSeventeen
import Erdos722PrescribedCompanions

/-! Six local companions independently retain or omit the marked block, and
have no further pairwise intersections. -/
namespace Erdos722.FivePointSharing
open Finset BlockRefinements FiveIntersectionSpectrum
noncomputable section

private def slot (take : Fin 6 → Bool) (i : Fin 6) : Fin 13 :=
  if take i then ⟨i.val+1,by omega⟩ else ⟨i.val+7,by omega⟩

private theorem slot_injective (take : Fin 6 → Bool) : Function.Injective (slot take) := by
  intro i j eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  cases e : take i <;> cases f : take j <;> simp only [slot,e,f,Bool.false_eq_true,if_false,if_true] at h <;> omega

private theorem local_option (take : Fin 6 → Bool) :
    (∀ i,pattern ∩ optionBlocks (slot take i) = markedBlock rootBlock (take i)) ∧
    ∀ i j,i≠j → optionBlocks (slot take i) ∩ optionBlocks (slot take j) =
      markedBlock rootBlock (take i && take j) := by
  have pair (x y : Fin 13) (ne : x≠y) :
      optionBlocks x ∩ optionBlocks y = if x.val≤6 ∧ y.val≤6 then {rootBlock} else ∅ := by
    rcases lt_or_gt_of_ne ne with xy|yx
    · rw [intersections x y xy]
      have lt : x.val<y.val := xy
      split_ifs <;> first | rfl | omega
    · rw [inter_comm,intersections y x yx]
      have lt : y.val<x.val := yx
      split_ifs <;> first | rfl | omega
  have zero : optionBlocks 0=pattern := by simp [optionBlocks,perm_zero]
  have cap (i : Fin 6) : (slot take i).val≤6 ↔ take i=true := by
    cases e : take i <;> simp [slot,e]
  constructor
  · intro i
    have ne : (0:Fin 13)≠slot take i := by
      intro eq
      have h := congrArg Fin.val eq
      cases e : take i <;> simp [slot,e] at h
    rw [←zero,pair _ _ ne]
    simp [markedBlock,cap]
  · intro i j ne
    rw [pair _ _ (fun h => ne (slot_injective take h))]
    simp [markedBlock,cap]


private theorem marked_after (B : Finset (Fin 17)) (s : Equiv.Perm (Fin 17)) (b : Bool) :
    (markedBlock B b).map s.finsetCongr.toEmbedding = markedBlock (B.map s.toEmbedding) b := by
  cases b <;> simp [markedBlock]

theorem six_companions : HasCompanions pattern (Fin 6) := by
  intro B hB take
  obtain ⟨c,t,hr,hs⟩ := affine_transitivity hB
  let s := (dilate c).trans (shift t)
  have root : rootBlock.map s.toEmbedding=B := hr
  have sym : pattern.map s.finsetCongr.toEmbedding=pattern := hs
  obtain ⟨anchor,pairs⟩ := local_option take
  let g (i : Fin 6) := perm (slot take i)
  refine ⟨fun i => (g i).trans s,?_,?_⟩
  · intro i
    rw [map_after]
    have eq := congrArg (fun T : Finset (Finset (Fin 17)) => T.map s.finsetCongr.toEmbedding) (anchor i)
    simpa only [map_inter,sym,optionBlocks,marked_after,root,g] using eq
  · intro i j ne
    rw [map_after pattern (g i) s,map_after pattern (g j) s]
    have eq := congrArg (fun T : Finset (Finset (Fin 17)) => T.map s.finsetCongr.toEmbedding) (pairs i j ne)
    simpa only [map_inter,optionBlocks,marked_after,root,g] using eq

#print axioms six_companions
end
end Erdos722.FivePointSharing
