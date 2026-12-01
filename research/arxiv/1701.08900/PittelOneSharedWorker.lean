import PittelPrivateFirstChoices

/-! Construction and uniqueness of the stable assignment with one shared worker. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

def nextSlots {n : ℕ} (hn : 2≤n) : Fin n := ⟨1,hn⟩

noncomputable def award {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (a : W)
    (winner i : Fin n) : Fin n := if r i (firstSlots i)=a ∧ i≠winner then nextSlots hn else firstSlots i

theorem award_shared_iff {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (a : W)
    {winner : Fin n} (hw : r winner (firstSlots winner)=a) (i : Fin n) :
    r i (award hn r a winner i)=a ↔ i=winner := by
  by_cases hi : i=winner
  · subst i; simp [award,hw]
  · by_cases h : r i (firstSlots i)=a
    · have ne : r i (nextSlots hn)≠a := by
        rw [←h]
        exact (r i).injective.ne (by intro hh; have := congrArg Fin.val hh; contradiction)
      simp [award,h,hi,ne]
    · simp [award,h,hi]

theorem award_valid {n : ℕ} {W : Type*} (hn : 2≤n) {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) (w : W → Equiv.Perm (Fin n)) {winner : Fin n}
    (hw : r winner (firstSlots winner)=a)
    (best : ∀ i, r i (firstSlots i)=a → w a winner ≤ w a i) : Valid r w (award hn r a winner) := by
  constructor
  · intro i k h
    by_contra ne
    have ha := hp i _ k _ h ne
    exact ne (((award_shared_iff hn r a hw i).mp ha).trans
      ((award_shared_iff hn r a hw k).mp (h.symm.trans ha)).symm)
  · intro i j h
    by_cases he : r i (firstSlots i)=a ∧ i≠winner
    · have hj : j=firstSlots i := by
        simp only [award,if_pos he] at h
        exact Fin.ext (show j.val=0 by have := (show j.val<1 from h); omega)
      subst j
      rw [he.1]
      exact ⟨winner,(award_shared_iff hn r a hw winner).mpr rfl,best i he.1⟩
    · simp only [award,if_neg he] at h
      exact (Nat.not_lt_zero _ h).elim

theorem award_unique {n : ℕ} {W : Type*} (hn : 2≤n) {r : Rows n W} {a : W}
    (hp : PrivateExcept r a) (w : W → Equiv.Perm (Fin n)) {winner : Fin n}
    (hw : r winner (firstSlots winner)=a)
    (best : ∀ i, r i (firstSlots i)=a → w a winner ≤ w a i)
    {s : Fin n → Fin n} (hs : Valid r w s) : s=award hn r a winner := by
  have win := winner_at_first hp hs hw best
  funext i
  by_cases h : r i (firstSlots i)=a
  · by_cases e : i=winner
    · subst i; simpa [award] using win
    · rw [award,if_pos ⟨h,e⟩]
      have hl := slot_le_one hp hs i
      have hne : s i≠firstSlots i := by
        intro eq
        exact e (hs.1 (a₁:=i) (a₂:=winner) (by simp only [eq,win,h,hw]))
      apply Fin.ext
      change (s i).val=1
      have hz : (s i).val≠0 := fun h₀ => hne (Fin.ext h₀)
      omega
  · simpa [award,h] using private_first hp hs h

theorem unique_shared {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (a : W)
    (hp : PrivateExcept r a) (w : W → Equiv.Perm (Fin n)) : slotCount r w=1 := by
  classical
  let T := univ.filter (fun i => r i (firstSlots i)=a)
  change Nat.card {s // Valid r w s}=1
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  by_cases he : T.Nonempty
  · obtain ⟨i,hi,hmin⟩ := T.exists_min_image (w a) he
    have hh : r i (firstSlots i)=a := (mem_filter.mp hi).2
    have best j (hj : r j (firstSlots j)=a) := hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    exact ⟨⟨_,award_valid hn hp w hh best⟩,fun s => Subtype.ext (award_unique hn hp w hh best s.property)⟩
  · have none i : r i (firstSlots i)≠a := fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have hf : Valid r w firstSlots := by
      constructor
      · intro i j h
        by_contra hne
        exact none i (hp i _ j _ h hne)
      · intro i j h
        exact (Nat.not_lt_zero _ h).elim
    exact ⟨⟨_,hf⟩,fun s => Subtype.ext (funext fun i => private_first hp s.property (none i))⟩

#print axioms Arxiv.«1701.08900».RankPatterns.award_valid
#print axioms Arxiv.«1701.08900».RankPatterns.unique_shared

end Arxiv.«1701.08900».RankPatterns
