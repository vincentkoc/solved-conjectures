import Green1PhasePrefixObstruction
import Green1DyadicEdgeDeficits

/-! Half-density criterion for arbitrary finite sets of odd dyadic labels. -/

open Finset Green1OddTowerCardinalities Green1PhasePrefixObstruction Green1DyadicEdgeDeficits

namespace Green1DyadicPhaseCriterion

theorem card_family (B : Finset ℕ) (odd : ∀ b ∈ B, b%2=1) (n : ℕ) :
    (towerSet B n).card = n*B.card := by
  rw [card_layers odd (Subset.rfl : towerSet B n ⊆ towerSet B n)]
  have h (i : ℕ) (hi : i ∈ range n) : layer B (towerSet B n) i=B := by
    apply Subset.antisymm (layer_sub ..)
    exact fun b hb => mem_filter.mpr ⟨hb, mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨b,hb,rfl⟩⟩⟩
  calc (∑ i ∈ range n, (layer B (towerSet B n) i).card) = ∑ _i ∈ range n,B.card :=
         sum_congr rfl fun i hi => congrArg Finset.card (h i hi)
       _ = n*B.card := by simp

theorem complement_free {B p : Finset ℕ} (hp : p⊆B) (hf : IsSumFree (phases B p)) :
    IsSumFree (phases B (B\p)) := by
  have doubled {x} (hx : x ∈ phases B (B\p)) : x*2 ∈ phases B p := by
    obtain ⟨i,b,hb,rfl⟩ := hx
    refine ⟨i+1,b,?_,by rw [pow_succ,Nat.mul_assoc]⟩
    rw [active_step hp]
    by_cases e : i%2=0 <;> simpa [active,e] using hb
  rw [isSumFree_iff]
  intro x hx y hy hxy
  apply isSumFree_iff.mp hf _ (doubled hx) _ (doubled hy)
  simpa only [Nat.add_mul] using doubled hxy

theorem witness {B p : Finset ℕ} (hp : p⊆B) (hf : IsSumFree (phases B p)) (n : ℕ) :
    ∃ S ⊆ towerSet B n, IsSumFree (S : Set ℕ) ∧ (towerSet B n).card≤2*S.card := by
  classical
  let T := towerSet B n
  let F (p : Finset ℕ) := T.filter fun x => x ∈ phases B p
  have sub (u : Finset ℕ) : F u ⊆ T := filter_subset ..
  have free (u : Finset ℕ) (hu : IsSumFree (phases B u)) : IsSumFree (F u : Set ℕ) :=
    free_sub (fun _ h => (mem_filter.mp h).2) hu
  have cover : T ⊆ F p ∪ F (B\p) := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
    have ha : b ∈ active B p i ∨ b ∈ active B (B\p) i := by
      by_cases e : i%2=0 <;> by_cases h : b∈p <;> simp [active,e,h,hb]
    rcases ha with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨i,b,h,rfl⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,⟨i,b,h,rfl⟩⟩)
  have h := (card_le_card cover).trans (card_union_le ..)
  by_cases big : T.card≤2*(F p).card
  · exact ⟨F p,sub p,free p hf,big⟩
  · exact ⟨F _,sub _,free _ (complement_free hp hf),by change T.card ≤ 2*(F (B\p)).card; omega⟩

theorem strict_deficit (B : Finset ℕ) (odd : ∀ b ∈ B, b%2=1)
    (bad : ∀ p ⊆ B, ¬IsSumFree (phases B p)) :
    ∃ H > 0, ∀ n, ∀ S ⊆ towerSet B n, IsSumFree (S:Set ℕ) →
      2*S.card+n/H ≤ (n+1)*B.card := by
  obtain ⟨H,hH,hu⟩ := uniform_obstruction B bad
  refine ⟨H,hH,?_⟩
  intro n S hs hf
  let s (i : ℕ) := (layer B S i).card
  have cap (i : ℕ) : s i+s (i+1)≤B.card := adjacent_cap hf i
  have hole (t : ℕ) : ∃ j<H, s (t+j)+s (t+j+1)<B.card := by
    by_contra! he
    apply hu (layer B S t) (layer_sub ..)
    exact prefix_free_of_full hf t H fun j hj => le_antisymm (cap _) (he j hj)
  rw [card_layers odd hs]
  exact total_gap s B.card cap hole n

theorem half_iff (B : Finset ℕ) (odd : ∀ b ∈ B, b%2=1) :
    (∀ n, ∃ S ⊆ towerSet B n, IsSumFree (S:Set ℕ) ∧ (towerSet B n).card≤2*S.card) ↔
    ∃ p ⊆ B, IsSumFree (phases B p) := by
  constructor
  · intro all
    by_contra! bad
    obtain ⟨H,hH,gap⟩ := strict_deficit B odd bad
    let n := (B.card+1)*H
    obtain ⟨S,hs,hf,large⟩ := all n
    rw [card_family B odd] at large
    have h := gap n S hs hf
    have div : n/H=B.card+1 := Nat.mul_div_cancel _ hH
    rw [div,Nat.add_mul,one_mul] at h
    omega
  · rintro ⟨p,hp,hf⟩
    exact witness hp hf

end Green1DyadicPhaseCriterion
