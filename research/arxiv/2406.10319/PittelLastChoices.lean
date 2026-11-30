import FormalConjectures.Arxiv.«2406.10319».StableMatchingHyperbola

/-! # The last admissible choice in a preference row -/

open Finset StableMarriage
namespace Arxiv.«2406.10319».RankCollisions

def choices {n : ℕ} (A : Admissibility n) (m : Fin n) : Finset (Fin n) :=
  univ.filter fun w => A (m,w)

noncomputable def lastChoice {n : ℕ} (P : Profile n) (A : Admissibility n) (m : Fin n) :
    Option (Fin n) :=
  if h : (choices A m).Nonempty then
    some (Classical.choose ((choices A m).exists_max_image (P.manRank m) h))
  else none

theorem last_spec {n : ℕ} (P : Profile n) (A : Admissibility n) (m : Fin n) (w : Fin n) :
    lastChoice P A m = some w ↔ w ∈ choices A m ∧
      ∀ u ∈ choices A m, P.manRank m u ≤ P.manRank m w := by
  classical
  by_cases h : (choices A m).Nonempty
  · let ex := (choices A m).exists_max_image (P.manRank m) h
    have best := Classical.choose_spec ex
    change (if h' : (choices A m).Nonempty then _ else _) = _ ↔ _
    rw [dif_pos h,Option.some_inj]
    constructor
    · rintro rfl; exact best
    · rintro ⟨hw,top⟩
      exact (P.manRank m).injective (le_antisymm (top _ best.1) (best.2 _ hw))
  · simp [lastChoice,Finset.not_nonempty_iff_eq_empty.mp h]

/-- Missing the last available choice costs at least one rank unit. -/
theorem row_budget {n : ℕ} (P : Profile n) (A : Admissibility n) {m w : Fin n}
    (hw : w ∈ choices A m) :
    wifeRank P A m w + 1 ≤ (choices A m).card + (if lastChoice P A m = some w then 1 else 0) := by
  classical
  let S := univ.filter fun u : Fin n => A (m,u) ∧ P.manRank m u < P.manRank m w
  have hnot : w ∉ S := by simp [S]
  have sub : insert w S ⊆ choices A m := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hw
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  change 1+S.card+1 ≤ _
  by_cases best : lastChoice P A m = some w
  · rw [if_pos best]
    have h := card_le_card sub
    rw [card_insert_of_notMem hnot] at h
    omega
  · rw [if_neg best,add_zero]
    have missing : ∃ u ∈ choices A m, P.manRank m w < P.manRank m u := by
      by_contra! no
      exact best ((last_spec _ _ _ _).mpr ⟨hw,no⟩)
    obtain ⟨u,hu,above⟩ := missing
    have hu' : u ∉ insert w S := by
      intro h
      rcases mem_insert.mp h with rfl | h
      · exact lt_irrefl _ above
      · exact (not_lt_of_ge above.le) (mem_filter.mp h).2.2
    have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => hu' (eq.symm ▸ hu)⟩)
    rw [card_insert_of_notMem hnot] at h
    omega

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.last_spec
#print axioms Arxiv.«2406.10319».RankCollisions.row_budget
