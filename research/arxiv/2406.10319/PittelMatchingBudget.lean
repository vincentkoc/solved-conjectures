import PittelLastChoices

/-! # A rank budget for every admissible partial matching -/

open Finset StableMarriage
namespace Arxiv.«2406.10319».RankCollisions

def activeRows {n : ℕ} (A : Admissibility n) := univ.filter (fun m => (choices A m).Nonempty)

noncomputable def lastColumns {n : ℕ} (P : Profile n) (A : Admissibility n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => ∃ m, lastChoice P A m = some w

def edgeCount {n : ℕ} (A : Admissibility n) := ∑ m, (choices A m).card

theorem row_capacity {n : ℕ} (A : Admissibility n) :
    (∑ m, ((choices A m).card-1))+(activeRows A).card = edgeCount A := by
  classical
  have split (m : Fin n) : (choices A m).card-1+
      (if (choices A m).Nonempty then 1 else 0) = (choices A m).card := by
    split_ifs with h
    · have := card_pos.mpr h; omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  simpa only [edgeCount,activeRows,sum_add_distrib,Finset.card_filter] using
    sum_congr (s₁:=univ) rfl (fun m _ => split m)

theorem matching_budget {n : ℕ} (P : Profile n) (A : Admissibility n)
    (M : PartialMatching n) (admissible : ∀ e ∈ M.pairs, A e = true) :
    totalWifeRank P A M + (activeRows A).card ≤ edgeCount A + (lastColumns P A).card := by
  classical
  let perfect (e : Fin n × Fin n) := lastChoice P A e.1 = some e.2
  let S := M.pairs.filter perfect
  have injective : Set.InjOn Prod.snd (S : Set (Fin n × Fin n)) :=
    M.right_inj.mono (filter_subset _ _)
  have targets : S.image Prod.snd ⊆ lastColumns P A := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,e.1,(mem_filter.mp he).2⟩
  have size : S.card ≤ (lastColumns P A).card := by
    simpa only [card_image_of_injOn injective] using card_le_card targets
  let cap (m : Fin n) := (choices A m).card-1
  have rows : (∑ e ∈ M.pairs, cap e.1) ≤ ∑ m, cap m := by
    rw [← sum_image M.left_inj]
    exact sum_le_sum_of_subset (subset_univ _)
  have item (e : Fin n × Fin n) (he : e ∈ M.pairs) :
      wifeRank P A e.1 e.2 ≤ cap e.1 + (if perfect e then 1 else 0) := by
    have hw : e.2 ∈ choices A e.1 := mem_filter.mpr ⟨mem_univ _,admissible e he⟩
    have h := row_budget P A hw
    have hp := card_pos.mpr (show (choices A e.1).Nonempty from ⟨e.2,hw⟩)
    dsimp only [cap,perfect]
    omega
  have sum := sum_le_sum item
  rw [sum_add_distrib,← Finset.card_filter perfect M.pairs] at sum
  have cap_total := row_capacity A
  change (∑ m, cap m)+(activeRows A).card = _ at cap_total
  change totalWifeRank P A M ≤ (∑ e ∈ M.pairs, cap e.1)+S.card at sum
  omega

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.row_capacity
#print axioms Arxiv.«2406.10319».RankCollisions.matching_budget
