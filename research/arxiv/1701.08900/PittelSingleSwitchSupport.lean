import PittelMultiplicityCoefficient
import PittelStableRankExistence

/-! At the leading support size a market has either one stable matching or its single two-firm switch. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem choices_at_pair {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    (w : Fin (n^2-2) → Equiv.Perm (Fin n)) {i k : Fin n} (hik : i≠k) (hr : ReversedPair hn r i k)
    {s : Fin n → Fin n} (hs : Valid r w s) : s=firstSlots ∨ s=switchSlots hn i k := by
  have hd : n^2≤n^2-2+2 := by omega
  have base := base_valid r w (first_injective_of_tight_pair hn hd r hc hik hr)
  have move (j : Fin n) (h : s j≠firstSlots j) :
      (j=i ∨ j=k) ∧ s i=nextSlots hn ∧ s k=nextSlots hn := by
    have hl : firstSlots j<s j := Nat.pos_of_ne_zero (fun e => h (Fin.ext e))
    obtain ⟨l,hlj,_,sj,_,sl,hx,hy⟩ := tight_switch hn hd r hc w base hs hl
    have rev : ReversedPair hn r j l := ⟨sl ▸ hx,sj ▸ hy⟩
    rcases unique_reversed hn r hc hik hlj.symm hr rev with H | H
    · exact ⟨Or.inl H.1,H.1 ▸ sj,H.2 ▸ sl⟩
    · exact ⟨Or.inr H.1,H.2 ▸ sl,H.1 ▸ sj⟩
  by_cases h : s=firstSlots
  · exact Or.inl h
  · right
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    obtain ⟨_,si,sk⟩ := move j hj
    funext l
    by_cases he : l=i ∨ l=k
    · rw [switchSlots,if_pos he]
      rcases he with rfl | rfl
      · exact si
      · exact sk
    · rw [switchSlots,if_neg he]
      exact Classical.byContradiction (fun h => he (move l h).1)

theorem slot_le_two {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    (w : Fin (n^2-2) → Equiv.Perm (Fin n)) : slotCount r w≤2 := by
  classical
  by_cases h : 1<slotCount r w
  · have hd : n^2≤n^2-2+2 := by omega
    obtain ⟨i,k,hik,hr,_⟩ := (tight_nonunique_iff hn hd r hc w).mp h
    let f : {s // Valid r w s} → Bool := fun s => decide (s.val=firstSlots)
    have inj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      have iff : a.val=firstSlots ↔ b.val=firstSlots := by simpa [f] using he
      by_cases e : a.val=firstSlots
      · exact e.trans (iff.mp e).symm
      · have Ha := choices_at_pair hn r hc w hik hr a.property
        have Hb := choices_at_pair hn r hc w hik hr b.property
        exact (Ha.resolve_left e).trans (Hb.resolve_left (fun h => e (iff.mpr h))).symm
    simpa only [slotCount,Nat.card_eq_fintype_card,Fintype.card_bool] using Fintype.card_le_of_injective f inj
  · omega

theorem centered_value {n : ℕ} (hn : 2 ≤ n) (r : Rows n (Fin (n^2-2))) (hc : Covers r)
    (w : Fin (n^2-2) → Equiv.Perm (Fin n)) (f : ℕ → ℝ) :
    f (slotCount r w)-f 1 = multipleTest (slotCount r w)*(f 2-f 1) := by
  have lo := slot_pos r w
  have hi := slot_le_two hn r hc w
  rcases (show slotCount r w=1 ∨ slotCount r w=2 by omega) with h | h <;> simp [h,multipleTest]

#print axioms Arxiv.«1701.08900».RankPatterns.slot_le_two
#print axioms Arxiv.«1701.08900».RankPatterns.centered_value

end Arxiv.«1701.08900».RankPatterns
