import Erdos478DeficitAfterWindowErasures

/-! Surviving value-set deficit with a separate collision loss budget for
each erased set. -/
namespace Erdos478.DoublingErasures
open Finset
noncomputable section
variable {I A V : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq V]

theorem erased_pairs_sum_bound (J : Finset A) (E : Finset I) (lo hi : I → A) (f : A → V)
    (W : Finset (Finset A)) (cost : Finset A → ℕ) (upper : ∀ e∈E,hi e∈J) (lower : ∀ e∈E,lo e∈J)
    (different : Set.InjOn hi E) (separate : ∀ e∈E,∀ d∈E,lo e≠hi d)
    (agree : ∀ e∈E,f (lo e)=f (hi e))
    (one : ∀ w∈W,(E.filter (fun e => lo e∈w ∨ hi e∈w)).card≤cost w) :
    let S := J\W.biUnion id
    (S.image f).card+E.card≤S.card+∑ w∈W,cost w := by
  classical
  let lost (w : Finset A) := E.filter fun e => lo e∈w ∨ hi e∈w
  let bad := W.biUnion lost
  let keep := E\bad
  let S := J\W.biUnion id
  have loss : bad.card≤∑ w∈W,cost w := card_biUnion_le.trans (sum_le_sum one)
  have ok (e) (he : e∈keep) : lo e∈S ∧ hi e∈S := by
    obtain ⟨inE,clear⟩ := mem_sdiff.mp he
    refine ⟨mem_sdiff.mpr ⟨lower e inE,?_⟩,mem_sdiff.mpr ⟨upper e inE,?_⟩⟩
    · intro member
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp member
      exact clear (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨inE,Or.inl hit⟩⟩)
    · intro member
      obtain ⟨w,hw,hit⟩ := mem_biUnion.mp member
      exact clear (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨inE,Or.inr hit⟩⟩)
  have sub : keep⊆E := sdiff_subset
  have bound := RobustHalves.paired_image_bound S keep lo hi f (fun e he => (ok e he).2)
    (fun e he => (ok e he).1) (different.mono sub) (fun e he d hd => separate e (sub he) d (sub hd))
    (fun e he => agree e (sub he))
  have removed : E.card≤keep.card+bad.card := card_le_card_sdiff_add_card
  change (S.image f).card+E.card≤S.card+∑ w∈W,cost w
  omega

#print axioms erased_pairs_sum_bound
end
end Erdos478.DoublingErasures
