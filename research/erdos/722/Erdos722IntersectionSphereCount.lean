import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-! Count the possible second blocks at each intersection size with a fixed first block. -/
namespace Erdos722.GlobalOverlap
open Finset
variable {X : Type*} [DecidableEq X]

def sphere (U A : Finset X) (k i : ℕ) := (U.powersetCard k).filter fun B => (B∩A).card=i

theorem sphere_card {U A : Finset X} (sub : A⊆U) {i k : ℕ} (ik : i≤k) :
    (sphere U A k i).card=A.card.choose i*(U.card-A.card).choose (k-i) := by
  let S := (A.powersetCard i) ×ˢ ((U\A).powersetCard (k-i))
  have parts {I O : Finset X} (inside : I⊆A) (outside : O⊆U\A) :
      (I∪O)∩A=I ∧ (I∪O)\A=O := by
    have miss : ∀ x∈O,x∉A := fun x hx => (mem_sdiff.mp (outside hx)).2
    constructor
    · ext x
      simp only [mem_inter,mem_union]
      exact ⟨fun ⟨h,ha⟩ => h.resolve_right (fun ho => miss x ho ha),fun hi => ⟨Or.inl hi,inside hi⟩⟩
    · ext x
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,ha⟩ => h.resolve_left (fun hi => ha (inside hi)),fun ho => ⟨Or.inr ho,miss x ho⟩⟩
  have count : (sphere U A k i).card=S.card := by
    apply card_bij (fun B _ => (B∩A,B\A))
    · intro B hb
      obtain ⟨bm,inter⟩ := mem_filter.mp hb
      obtain ⟨bu,bk⟩ := mem_powersetCard.mp bm
      have dif : B\A⊆U\A := fun x hx => mem_sdiff.mpr ⟨bu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      have c := card_sdiff_add_card_inter B A
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,inter⟩,
        mem_powersetCard.mpr ⟨dif,by change (B\A).card=k-i;omega⟩⟩
    · intro B _ C _ eq
      obtain ⟨iEq,oEq⟩ := Prod.mk.inj eq
      simpa only [sdiff_union_inter] using congrArg₂ (fun a b : Finset X => a∪b) oEq iEq
    · rintro ⟨I,O⟩ hz
      obtain ⟨ri,ro⟩ := mem_product.mp hz
      obtain ⟨inside,numI⟩ := mem_powersetCard.mp ri
      obtain ⟨outside,numO⟩ := mem_powersetCard.mp ro
      obtain ⟨first,last⟩ := parts inside outside
      have disj : Disjoint I O := disjoint_left.mpr fun x hi ho => (mem_sdiff.mp (outside ho)).2 (inside hi)
      have incl : I∪O⊆U := union_subset (inside.trans sub) (outside.trans sdiff_subset)
      have size : (I∪O).card=k := by rw [card_union_of_disjoint disj,numI,numO];omega
      exact ⟨I∪O,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨incl,size⟩,first ▸ numI⟩,Prod.ext first last⟩
  simpa only [S,card_product,card_powersetCard,card_sdiff_of_subset sub] using count

#print axioms sphere
#print axioms sphere_card
end Erdos722.GlobalOverlap
