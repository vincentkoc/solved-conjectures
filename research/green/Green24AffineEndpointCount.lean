import Mathlib

/-! # Ordered endpoint pairs for affine copies of {0,1,3} -/

namespace Green24AffineEndpointCount

open Finset

def copies (A : Finset ℤ) := (A ×ˢ A).filter fun xy =>
  xy.1 ≠ xy.2 ∧ xy.1+3*(xy.2-xy.1) ∈ A

def endpoints (A : Finset ℤ) := (A ×ˢ A).filter fun xz =>
  xz.1 ≠ xz.2 ∧ (xz.2-xz.1)%3 = 0

def third (x z : ℤ) := x+(z-x)/3

def missing (A : Finset ℤ) := (endpoints A).filter fun xz => third xz.1 xz.2 ∉ A

theorem count_decomposition (A : Finset ℤ) :
    (copies A).card + (missing A).card = (endpoints A).card := by
  let f (xy : ℤ × ℤ) := (xy.1,xy.1+3*(xy.2-xy.1))
  have fi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    dsimp [f] at a b
    exact Prod.ext a (by omega)
  have image : (copies A).image f = (endpoints A).filter fun xz => third xz.1 xz.2 ∈ A := by
    apply Finset.ext
    rintro ⟨x,z⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,mem,eq⟩ := mem_image.mp h
      obtain ⟨pair,hne,hz⟩ := mem_filter.mp mem
      obtain ⟨hu,hv⟩ := mem_product.mp pair
      change (u,u+3*(v-u)) = (x,z) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,hz⟩,by omega,by omega⟩,by simpa [third] using hv⟩
    · intro h
      obtain ⟨mem,hm⟩ := mem_filter.mp h
      obtain ⟨pair,hne,dv⟩ := mem_filter.mp mem
      obtain ⟨hx,hz⟩ := mem_product.mp pair
      change (z-x)%3 = 0 at dv
      change x ≠ z at hne
      have last : x+3*(third x z-x) = z := by unfold third; omega
      refine mem_image.mpr ⟨(x,third x z),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hm⟩,?_,?_⟩,Prod.ext rfl last⟩
      · change x ≠ third x z; omega
      · simpa only [last] using hz
  rw [← card_image_of_injective (copies A) fi,image]
  exact card_filter_add_card_filter_not _

/-- Closing all compatible endpoint pairs under one trisection is equivalent
to attaining their count; reversing the ordered pair supplies the other point. -/
theorem saturates_iff (A : Finset ℤ) :
    (copies A).card = (endpoints A).card ↔
    ∀ x ∈ A, ∀ z ∈ A, (z-x)%3 = 0 → third x z ∈ A := by
  have count := count_decomposition A
  constructor
  · intro eq x hx z hz congr
    by_cases same : x=z
    · subst z; simpa [third] using hx
    by_contra miss
    have mem : (x,z) ∈ missing A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,same,congr⟩,miss⟩
    have positive := card_pos.mpr ⟨_,mem⟩
    omega
  · intro closed
    have empty : missing A = ∅ := eq_empty_iff_forall_notMem.mpr <| by
      rintro ⟨x,z⟩ hm
      obtain ⟨mem,miss⟩ := mem_filter.mp hm
      obtain ⟨pair,_,congr⟩ := mem_filter.mp mem
      obtain ⟨hx,hz⟩ := mem_product.mp pair
      exact miss (closed _ hx _ hz congr)
    simp [empty] at count
    exact count

end Green24AffineEndpointCount

#print axioms Green24AffineEndpointCount.copies
#print axioms Green24AffineEndpointCount.endpoints
#print axioms Green24AffineEndpointCount.third
#print axioms Green24AffineEndpointCount.missing
#print axioms Green24AffineEndpointCount.count_decomposition
#print axioms Green24AffineEndpointCount.saturates_iff
