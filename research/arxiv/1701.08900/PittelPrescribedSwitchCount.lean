import PittelReversedPairSlots

/-! Enumerate the covering rankings with a prescribed reversed pair of firms. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

abbrev ReversedCover {n d : ℕ} (hn : 2 ≤ n) (i k : Fin n) :=
  {r : {r : Rows n (Fin d) // Covers r} // ReversedPair hn r.val i k}

def readName {n d : ℕ} (hn : 2 ≤ n) (k : Fin n) (r : Rows n (Fin d)) (z : FreeSlots hn k) := r z.val.1 z.val.2

theorem read_fold {n d : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k) (r : Rows n (Fin d))
    (hr : ReversedPair hn r i k) (z : Fin n × Fin n) :
    readName hn k r (foldSlot hn hik z)=r z.1 z.2 := by
  unfold foldSlot
  split
  · rename_i he; subst z; exact hr.2.symm
  · split
    · rename_i he; subst z; exact hr.1
    · rfl

theorem read_bijective {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k)
    (r : ReversedCover (d:=n^2-2) hn i k) : Function.Bijective (readName hn k r.val.val) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro a
    obtain ⟨p,j,ha⟩ := r.val.property a
    exact ⟨foldSlot hn hik (p,j),(read_fold hn hik r.val.val r.property (p,j)).trans ha⟩
  · simp only [free_card,Fintype.card_fin]

noncomputable def reversedCoverEquiv {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k) :
    ReversedCover (d:=n^2-2) hn i k ≃ (FreeSlots hn k ≃ Fin (n^2-2)) where
  toFun r := Equiv.ofBijective _ (read_bijective hn hik r)
  invFun e := ⟨⟨rowsOfNames hn hik e,named_cover hn hik e⟩,named_reversed hn hik e⟩
  left_inv r := by
    apply Subtype.ext; apply Subtype.ext
    funext p
    exact Function.Embedding.ext (fun j => read_fold hn hik r.val.val r.property (p,j))
  right_inv e := by
    apply Equiv.ext
    intro z
    change e (foldSlot hn hik z.val)=e z
    rw [fold_free]

theorem reversed_card {n : ℕ} (hn : 2 ≤ n) {i k : Fin n} (hik : i≠k) :
    Fintype.card (ReversedCover (d:=n^2-2) hn i k)=(n^2-2).factorial := by
  let e : FreeSlots hn k ≃ Fin (n^2-2) := Fintype.equivOfCardEq (by simp [free_card])
  rw [Fintype.card_congr (reversedCoverEquiv hn hik),Fintype.card_equiv e,free_card]

#print axioms Arxiv.«1701.08900».RankPatterns.reversedCoverEquiv
#print axioms Arxiv.«1701.08900».RankPatterns.reversed_card

end Arxiv.«1701.08900».RankPatterns
