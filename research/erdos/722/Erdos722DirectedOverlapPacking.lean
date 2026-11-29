import Erdos722LocalOverlapMoments

/-! A uniform outgoing degree bound suffices for packing against a directed relation. -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section

theorem directed_selection {X : Type*} [DecidableEq X] (bad : X→Finset X) (self : ∀ x,x∈bad x)
    {D : ℝ} (cap : ∀ x,((bad x).card:ℝ)≤D) (S : Finset X) :
    ∃ W⊆S,(∀ x∈W,∀ y∈W,x≠y → x∉bad y) ∧ (S.card:ℝ)≤W.card*(2*D) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let incoming (x : X) := S.filter fun y => x∈bad y
      have mass : (∑ x∈S,((incoming x).card:ℝ))=∑ x∈S,((S∩bad x).card:ℝ) := by
        exact_mod_cast load_total S bad S
      have total : (∑ x∈S,((incoming x).card:ℝ))≤∑ _x∈S,D := by
        rw [mass];exact sum_le_sum fun x _ => (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (cap x)
      obtain ⟨x,hx,small⟩ := exists_le_of_sum_le hn total
      let R := bad x ∪ incoming x
      let U := S \ R
      have removed : x∈R := mem_union_left _ (self x)
      have ex : x∉U := fun h => (mem_sdiff.mp h).2 removed
      have sub : U⊆S := sdiff_subset
      have strict : U⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ex (eq.symm ▸ hx)⟩
      obtain ⟨W,sw,apart,bound⟩ := ih U strict
      have fresh : x∉W := fun h => ex (sw h)
      have avoids (y : X) (hy : y∈W) : y∉bad x ∧ x∉bad y := by
        have out := (mem_sdiff.mp (sw hy)).2
        exact ⟨fun h => out (mem_union_left _ h),
          fun h => out (mem_union_right _ (mem_filter.mpr ⟨sub (sw hy),h⟩))⟩
      refine ⟨insert x W,insert_subset hx (sw.trans sub),?_,?_⟩
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl | ha
        · exact (avoids b ((mem_insert.mp hb).resolve_left ne.symm)).2
        · rcases mem_insert.mp hb with hx' | hb'
          · subst b;exact (avoids a ha).1
          · exact apart a ha b hb' ne
      · have cost : (R.card:ℝ)≤2*D := by
          have a : (R.card:ℝ)≤(bad x).card+((incoming x).card:ℝ) := by exact_mod_cast card_union_le (bad x) (incoming x)
          linarith only [a,cap x,small]
        have cover : (S.card:ℝ)≤(U.card:ℝ)+R.card := by exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=R))
        rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
        linarith only [cover,bound,cost]
    · refine ⟨∅,empty_subset _,by simp,?_⟩
      simp only [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul,le_refl]

#print axioms directed_selection
end
end Erdos722.BlockRefinements