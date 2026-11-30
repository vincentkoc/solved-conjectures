import Green51DisjointTranslateExtensions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-! # Sharp finite counts of disjoint translate packings -/

open scoped Pointwise

open Finset
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

theorem mem_packings {A B : Finset G} {j : ℕ} : B∈packings A j ↔ B.card=j ∧ packing B A := by
  simp [packings]

theorem packing_recurrence {A : Finset G} (pos : A.Nonempty) (j : ℕ) :
    (packings A (j+1)).card*(j+1)≤(packings A j).card*(Fintype.card G-j*A.card) := by
  classical
  let rel (B C : Finset G) := B⊆C
  have cols (C : Finset G) (hc : C∈packings A (j+1)) :
      j+1≤((packings A j).bipartiteBelow rel C).card := by
    obtain ⟨sz,pc⟩ := mem_packings.mp hc
    have eq : (packings A j).bipartiteBelow rel C=C.powersetCard j := by
      ext B
      simp only [mem_bipartiteBelow,mem_packings,mem_powersetCard,rel]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,pack_mono h.1 pc⟩,h.1⟩⟩
    simp [eq,card_powersetCard,sz]
  have rows (B : Finset G) (hb : B∈packings A j) :
      ((packings A (j+1)).bipartiteAbove rel B).card≤Fintype.card G-j*A.card := by
    obtain ⟨sz,pb⟩ := mem_packings.mp hb
    refine (card_le_card_of_surjOn (s:=extensions A B) (fun x => insert x B) ?_).trans ?_
    · intro C hc
      obtain ⟨mem,inc⟩ := mem_filter.mp hc
      obtain ⟨szC,pc⟩ := mem_packings.mp mem
      change B⊆C at inc
      have d : (C\B).card=1 := by rw [card_sdiff_of_subset inc,sz,szC];omega
      obtain ⟨x,single⟩ := card_eq_one.mp d
      have hx : x∈C\B := by rw [single];simp
      have eq : insert x B=C := by rw [←singleton_union,←single,sdiff_union_of_subset inc]
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2,by simpa [eq] using pc⟩,eq⟩
    · simpa [sz] using extension_bound pos pb
  simpa only [nsmul_eq_mul,Nat.cast_id] using card_nsmul_le_card_nsmul' rel cols rows

theorem packing_count {A : Finset G} {b : ℕ} (pos : A.Nonempty) (order : Fintype.card G=b*A.card) (j : ℕ) :
    (packings A j).card≤b.choose j*A.card^j := by
  induction j with
  | zero =>
    have sub : packings A 0⊆univ.powersetCard 0 := filter_subset _ _
    simpa using card_le_card sub
  | succ j ih =>
    have bound := packing_recurrence pos j
    rw [order,←Nat.sub_mul] at bound
    apply Nat.le_of_mul_le_mul_right (c:=j+1) _ (by omega)
    calc (packings A (j+1)).card*(j+1) ≤ _ := bound
         _ ≤ (b.choose j*A.card^j)*((b-j)*A.card) := Nat.mul_le_mul_right _ ih
         _ = (b.choose j*(b-j))*(A.card^(j+1)) := by rw [pow_succ];ring
         _ = (b.choose (j+1)*A.card^(j+1))*(j+1) := by rw [←Nat.choose_succ_right_eq];ring

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.mem_packings
#print axioms Green51ExactTilingMenus.packing_recurrence
#print axioms Green51ExactTilingMenus.packing_count
