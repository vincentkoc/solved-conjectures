import Mathlib

/-! # A finite covering bound from blocked neighbours -/

namespace Green70VisiblePatchCover

open Finset

theorem exists_patch {α : Type*} [DecidableEq α] (E : Finset α) (R : α → α → Prop)
    [DecidableRel R] (sym : ∀ {x y}, R x y → R y x) (b : ℕ)
    (hdeg : ∀ x ∈ E, (E.filter (fun y => x ≠ y ∧ ¬ R x y)).card ≤ b)
    :
    ∃ S ⊆ E, (S : Set α).Pairwise R ∧ E.card ≤ S.card*(b+1) := by
  classical
  let F : Finset (Finset α) := E.powerset.filter (fun (S : Finset α) => (S : Set α).Pairwise R)
  have hF : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨S,hS,hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hSE,hR⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hSE
  refine ⟨S,hs,hR,?_⟩
  let B (x : α) := insert x (E.filter (fun y => x ≠ y ∧ ¬ R x y))
  have cover : E ⊆ S.biUnion B := by
    intro y hy
    by_cases h : y ∈ S
    · exact Finset.mem_biUnion.mpr ⟨y,h,Finset.mem_insert_self _ _⟩
    · by_contra hout
      have hg (x : α) (hx : x ∈ S) : R x y := by
        by_contra hxy
        apply hout
        refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_insert_of_mem ?_⟩
        exact Finset.mem_filter.mpr ⟨hy, fun e => h (e ▸ hx), hxy⟩
      have he : insert y S ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hs),?_⟩
        rw [Finset.coe_insert]
        exact hR.insert (fun x hx _ => ⟨sym (hg x hx),hg x hx⟩)
      have hc := hmax _ he
      rw [Finset.card_insert_of_notMem h] at hc
      omega
  calc
    E.card ≤ (S.biUnion B).card := Finset.card_le_card cover
    _ ≤ ∑ x ∈ S, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, (b+1) := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (hdeg x (hs hx)))
    _ = S.card*(b+1) := by simp

end Green70VisiblePatchCover

#print axioms Green70VisiblePatchCover.exists_patch
