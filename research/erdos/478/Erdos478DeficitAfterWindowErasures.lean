import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Value-set deficit certified by disjoint pairs after erasing sets of indices. -/
namespace Erdos478.RobustHalves
open Finset
noncomputable section
variable {I A V : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq V]

omit [DecidableEq I] in
theorem paired_image_bound (J : Finset A) (E : Finset I) (lo hi : I → A) (f : A → V)
    (upper : ∀ e∈E,hi e∈J) (lower : ∀ e∈E,lo e∈J) (different : Set.InjOn hi E)
    (separate : ∀ e∈E,∀ d∈E,lo e≠hi d) (agree : ∀ e∈E,f (lo e)=f (hi e)) :
    (J.image f).card+E.card≤J.card := by
  classical
  let T := E.image hi
  have sub : T⊆J := by intro x h; obtain ⟨e,mem,rfl⟩ := mem_image.mp h;exact upper e mem
  have image : J.image f⊆(J\T).image f := by
    intro x hit
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
    by_cases isUpper : y∈T
    · obtain ⟨e,mem,rfl⟩ := mem_image.mp isUpper
      refine mem_image.mpr ⟨lo e,mem_sdiff.mpr ⟨lower e mem,?_⟩,agree e mem⟩
      intro bad
      obtain ⟨d,hd,eq⟩ := mem_image.mp bad
      exact separate e mem d hd eq.symm
    · exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,isUpper⟩,rfl⟩
  have len : T.card=E.card := card_image_of_injOn different
  have rest := card_sdiff_add_card_eq_card sub
  exact (Nat.add_le_add_right ((card_le_card image).trans card_image_le) _).trans_eq (len ▸ rest)

theorem erased_pairs_bound (J : Finset A) (E : Finset I) (lo hi : I → A) (f : A → V)
    (W : Finset (Finset A)) (upper : ∀ e∈E,hi e∈J) (lower : ∀ e∈E,lo e∈J)
    (different : Set.InjOn hi E) (separate : ∀ e∈E,∀ d∈E,lo e≠hi d)
    (agree : ∀ e∈E,f (lo e)=f (hi e))
    (one : ∀ w∈W,(E.filter (fun e => lo e∈w ∨ hi e∈w)).card≤1) :
    let S := J\W.biUnion id
    (S.image f).card+E.card≤S.card+W.card := by
  classical
  let lost (w : Finset A) := E.filter fun e => lo e∈w ∨ hi e∈w
  let bad := W.biUnion lost
  let keep := E\bad
  let S := J\W.biUnion id
  have loss : bad.card≤W.card := (card_biUnion_le.trans (sum_le_sum one)).trans_eq (by simp)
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
  have bound := paired_image_bound S keep lo hi f (fun e he => (ok e he).2)
    (fun e he => (ok e he).1) (different.mono sub) (fun e he d hd => separate e (sub he) d (sub hd))
    (fun e he => agree e (sub he))
  have removed : E.card≤keep.card+bad.card := card_le_card_sdiff_add_card
  change (S.image f).card+E.card≤S.card+W.card
  omega

#print axioms paired_image_bound
#print axioms erased_pairs_bound
end
end Erdos478.RobustHalves
