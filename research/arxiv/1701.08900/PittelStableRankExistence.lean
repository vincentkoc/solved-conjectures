import PittelHeldProposals

/-! A maximal collection of proposal prefixes with at most one held offer per firm yields stability. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

theorem full_holds {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n)) :
    ∃ t : Prefix n, Scarce r w t ∧ ∀ i, ∃ x, Held r w t i x := by
  classical
  let good := univ.filter (Scarce r w)
  let init : Prefix n := fun _ => ⟨0,by omega⟩
  have nonempty : good.Nonempty := by
    refine ⟨init,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i x _ hx _
    obtain ⟨j,hj,_⟩ := hx.1
    exact (Nat.not_lt_zero j.val hj).elim
  let total := fun t : Prefix n => ∑ i, (t i).val
  obtain ⟨t,hgood,largest⟩ := good.exists_max_image total nonempty
  have hs := (mem_filter.mp hgood).2
  refine ⟨t,hs,?_⟩
  intro i
  by_contra! hi
  have hn := unheld_has_rank r w t hs i hi
  have hl := largest (advance t i hn) (mem_filter.mpr ⟨mem_univ _,advance_scarce r w t hs i hi hn⟩)
  apply (not_lt_of_ge hl)
  apply sum_lt_sum
  · intro j _
    by_cases h : j=i
    · subst j; simp [advance]
    · simp [advance,h]
  · exact ⟨i,mem_univ _,by simp [advance]⟩

theorem exists_slots {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n)) :
    ∃ s, Valid r w s := by
  classical
  obtain ⟨t,hs,h⟩ := full_holds r w
  choose x hx using h
  choose s hlt he using fun i => (hx i).1
  refine ⟨s,?_,?_⟩
  · intro i k eq
    change r i (s i)=r k (s k) at eq
    rw [he,he] at eq
    exact held_unique_firm (hx i) (eq.symm ▸ hx k)
  · intro i j hj
    have ho : Offered r t i (r i j) := ⟨j,lt_trans hj (hlt i),rfl⟩
    obtain ⟨k,hk⟩ := offered_is_held w ho
    exact ⟨k,(he k).trans (hs k _ _ (hx k) hk),hk.2 i ho⟩

theorem slot_pos {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n)) :
    0<slotCount r w := by
  classical
  obtain ⟨s,hs⟩ := exists_slots r w
  let _ : Nonempty {s // Valid r w s} := ⟨⟨s,hs⟩⟩
  exact Nat.card_pos

#print axioms Arxiv.«1701.08900».RankPatterns.exists_slots
#print axioms Arxiv.«1701.08900».RankPatterns.slot_pos

end Arxiv.«1701.08900».RankPatterns
