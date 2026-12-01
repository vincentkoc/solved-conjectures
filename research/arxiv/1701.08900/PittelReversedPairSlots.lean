import PittelWorkerVoteProbability

/-! Delete the second firm's two repeated slots and keep one representative per worker. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

abbrev FreeSlots {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :=
  {z : Fin n × Fin n // z≠(k,firstSlots k) ∧ z≠(k,nextSlots hn)}

def foldSlot {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k)
    (z : Fin n × Fin n) : FreeSlots hn k :=
  if h : z=(k,firstSlots k) then
    ⟨(i,nextSlots hn),fun e => hik (congrArg Prod.fst e),fun e => hik (congrArg Prod.fst e)⟩
  else if h' : z=(k,nextSlots hn) then
    ⟨(i,firstSlots i),fun e => hik (congrArg Prod.fst e),fun e => hik (congrArg Prod.fst e)⟩
  else ⟨z,h,h'⟩

theorem fold_free {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k) (z : FreeSlots hn k) :
    foldSlot hn hik z.val=z := by simp [foldSlot,z.property.1,z.property.2]

theorem zero_ne_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : firstSlots i≠nextSlots hn := by
  intro e
  have := congrArg Fin.val e
  contradiction

theorem fold_row_injective {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k) (p : Fin n) :
    Function.Injective (fun j => foldSlot hn hik (p,j)) := by
  intro a b eq
  have H := congrArg Subtype.val eq
  have hz := zero_ne_one hn k
  have hz' := zero_ne_one hn i
  simp only [foldSlot] at H
  split_ifs at H <;> grind

theorem free_card {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    Fintype.card (FreeSlots hn k)=n^2-2 := by
  classical
  let s : Finset (Fin n × Fin n) := {(k,firstSlots k),(k,nextSlots hn)}
  have E : FreeSlots hn k ≃ ↥(univ \ s) :=
    { toFun := fun z => ⟨z.val,by simpa [s,not_or] using z.property⟩
      invFun := fun z => ⟨z.val,by
        have H := (mem_sdiff.mp z.property).2
        exact ⟨fun e => H (by simp [s,e]),fun e => H (by simp [s,e])⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr E,Fintype.card_coe,card_sdiff_of_subset (subset_univ s),card_univ]
  simp [s,zero_ne_one hn k,pow_two]

def rowsOfNames {n d : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k)
    (e : FreeSlots hn k ≃ Fin d) : Rows n (Fin d) :=
  fun p => ⟨fun j => e (foldSlot hn hik (p,j)), e.injective.comp (fold_row_injective hn hik p)⟩

theorem named_cover {n d : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k)
    (e : FreeSlots hn k ≃ Fin d) : Covers (rowsOfNames hn hik e) := by
  intro a
  let z := e.symm a
  refine ⟨z.val.1,z.val.2,?_⟩
  change e (foldSlot hn hik z.val)=a
  rw [fold_free]
  exact e.apply_symm_apply a

theorem named_reversed {n d : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k)
    (e : FreeSlots hn k ≃ Fin d) : ReversedPair hn (rowsOfNames hn hik e) i k := by
  simp [ReversedPair,rowsOfNames,foldSlot,hik,(zero_ne_one hn k).symm]

#print axioms Arxiv.«1701.08900».RankPatterns.free_card
#print axioms Arxiv.«1701.08900».RankPatterns.named_reversed

end Arxiv.«1701.08900».RankPatterns
