import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Colouring local blocks by matchings with a uniform degree bound -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section

theorem bounded_colouring {B : Type*} [DecidableEq B] (R : B → B → Prop) [DecidableRel R]
    (symm : ∀ a b,R a b → R b a) (D : Finset B) (d : ℕ)
    (bound : ∀ a∈D,(D.filter (fun b => b≠a ∧ R a b)).card≤d) :
    ∃ c : B → Fin (d+1), ∀ a∈D,∀ b∈D,a≠b → R a b → c a≠c b := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x D fresh ih =>
    have smaller (a : B) (ha : a∈D) : (D.filter (fun b => b≠a ∧ R a b)).card≤d :=
      (card_le_card (filter_subset_filter _ (subset_insert x D))).trans (bound a (mem_insert_of_mem ha))
    obtain ⟨c,proper⟩ := ih smaller
    let N := D.filter fun b => b≠x ∧ R x b
    have cap : N.card≤d :=
      (card_le_card (filter_subset_filter _ (subset_insert x D))).trans (bound x (mem_insert_self ..))
    have thin : (N.image c).card<(univ : Finset (Fin (d+1))).card := by
      simpa only [card_univ,Fintype.card_fin] using Nat.lt_succ_of_le (card_image_le.trans cap)
    obtain ⟨z,_,missing⟩ := exists_mem_notMem_of_card_lt_card thin
    let f (a : B) := if a=x then z else c a
    have avoid (b : B) (hb : b∈D) (hr : R x b) : c b≠z := by
      have ne : b≠x := fun h => fresh (h ▸ hb)
      exact fun eq => missing (eq ▸ mem_image_of_mem c (mem_filter.mpr ⟨hb,ne,hr⟩ : b∈N))
    refine ⟨f,?_⟩
    intro a ha b hb ne hr
    rcases mem_insert.mp ha with haX|haD
    · subst a
      have old : b∈D := mem_of_mem_insert_of_ne hb ne.symm
      simpa only [f,if_pos rfl,if_neg ne.symm] using (avoid b old hr).symm
    · have ax : a≠x := fun h => fresh (h ▸ haD)
      rcases mem_insert.mp hb with hbX|hbD
      · subst b
        simpa only [f,if_pos rfl,if_neg ax] using avoid a haD (symm a x hr)
      · have bx : b≠x := fun h => fresh (h ▸ hbD)
        simpa only [f,if_neg ax,if_neg bx] using proper a haD b hbD ne hr

/-- Each block conflicts only through its points; local replication bounds give matching colours. -/
theorem matching_colours {X : Type*} [DecidableEq X] (D : Finset (Finset X)) {k r : ℕ}
    (uniform : ∀ A∈D,A.card=k) (rep : ∀ x,(D.filter fun B => x∈B).card≤r) :
    ∃ c : Finset X → Fin (k*r+1),∀ a,
      ((D.filter fun B => c B=a):Set (Finset X)).PairwiseDisjoint id := by
  classical
  let touch (A B : Finset X) := ¬Disjoint A B
  have bound (A : Finset X) (ha : A∈D) : (D.filter fun B => B≠A ∧ touch A B).card≤k*r := by
    let star (x : X) := D.filter fun B => x∈B
    have sub : (D.filter fun B => B≠A ∧ touch A B)⊆A.biUnion star := by
      intro B hB
      obtain ⟨hb,_,meet⟩ := mem_filter.mp hB
      obtain ⟨x,inter⟩ := not_disjoint_iff_nonempty_inter.mp meet
      obtain ⟨hx,xb⟩ := mem_inter.mp inter
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hb,xb⟩⟩
    calc _ ≤ _ := card_le_card sub
         _ ≤ ∑ x∈A,(star x).card := card_biUnion_le
         _ ≤ ∑ _x∈A,r := sum_le_sum (fun x _ => rep x)
         _ = _ := by simp [uniform A ha]
  obtain ⟨c,proper⟩ := bounded_colouring touch (fun _ _ h => fun d => h d.symm) D (k*r) bound
  refine ⟨c,?_⟩
  intro a B hB C hC ne
  obtain ⟨hb,cb⟩ := mem_filter.mp hB
  obtain ⟨hc,cc⟩ := mem_filter.mp hC
  by_contra hit
  exact proper B hb C hc ne hit (cb.trans cc.symm)

#print axioms bounded_colouring
#print axioms matching_colours
end
end Erdos722.BlockRefinements
