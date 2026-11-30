import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Packing translates of a fixed finite subset -/

open scoped Pointwise

open Finset
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

def packing (B A : Finset G) : Prop :=
  Set.InjOn (fun p : G × G => p.1+p.2) (↑(B ×ˢ A) : Set (G × G))

noncomputable def packings (A : Finset G) (j : ℕ) := (univ.powersetCard j).filter (packing · A)

noncomputable def extensions (A B : Finset G) := univ.filter (fun x => x∉B ∧ packing (insert x B) A)

theorem pack_card {B A : Finset G} : packing B A ↔ (B+A).card=B.card*A.card := by
  simpa only [packing,coe_product] using (card_add_iff (s:=B) (t:=A)).symm

theorem pack_mono {A B C : Finset G} (inc : B⊆C) (h : packing C A) : packing B A := by
  apply h.mono
  intro p hp
  exact mem_product.mpr ⟨inc (mem_product.mp hp).1,(mem_product.mp hp).2⟩

theorem extension_bound {A B : Finset G} (pos : A.Nonempty) (packed : packing B A) :
    (extensions A B).card≤Fintype.card G-B.card*A.card := by
  obtain ⟨a,ha⟩ := pos
  have hbound : (extensions A B).card≤(univ\(B+A)).card := by
    apply card_le_card_of_injOn (fun x => x+a) _ (add_left_injective a).injOn
    intro x hx
    obtain ⟨off,h⟩ := (mem_filter.mp hx).2
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro z
    obtain ⟨y,hy,w,hw,eq⟩ := mem_add.mp z
    have clash : (y,w)=(x,a) := h (mem_product.mpr ⟨mem_insert_of_mem hy,hw⟩)
      (mem_product.mpr ⟨mem_insert_self x B,ha⟩) eq
    have yx : y=x := congrArg Prod.fst clash
    exact off (yx ▸ hy)
  simpa [card_sdiff_of_subset (subset_univ (B+A)),pack_card.mp packed] using hbound

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.packing
#print axioms Green51ExactTilingMenus.packings
#print axioms Green51ExactTilingMenus.extensions
#print axioms Green51ExactTilingMenus.pack_card
#print axioms Green51ExactTilingMenus.pack_mono
#print axioms Green51ExactTilingMenus.extension_bound
