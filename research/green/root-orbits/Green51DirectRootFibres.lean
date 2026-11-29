import Green51PuncturedFibreSums

/-! # Every mixed sum of a root of a one-hole slab has a unique representation -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem mixed_injective {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) :
    Set.InjOn (fun z : V×V => z.1+z.2) ↑(C×ˢD) := by
  rintro ⟨c,d⟩ h ⟨e,f⟩ h' eq
  change c+d=e+f at eq
  obtain ⟨hc,hd⟩ := mem_product.mp h
  obtain ⟨he,hf⟩ := mem_product.mp h'
  have same : c+e=d+f := calc
    c+e = (c+e)+(d+d) := by rw [ZModModule.add_self,add_zero]
    _ = (c+d)+(e+d) := by ac_rfl
    _ = (e+f)+(e+d) := by rw [eq]
    _ = (e+e)+(d+f) := by ac_rfl
    _ = d+f := by rw [ZModModule.add_self,zero_add]
  have cancel := separated_squares cross cover only (add_mem_add hc he) (same ▸ add_mem_add hd hf)
  have ce : c=e := add_right_cancel (cancel.trans (ZModModule.add_self e).symm)
  exact Prod.ext ce (add_left_cancel (ce ▸ eq))

theorem direct_product_card {C D B : Finset V} {u : V} (cross : C+D=B)
    (cover : (C+C)∪(D+D)=univ.erase u) (only : B+B=univ.erase u) :
    C.card*D.card=B.card := by
  have im : (C×ˢD).image (fun z : V×V => z.1+z.2)=B := by
    rw [←cross]
    ext z
    constructor
    · intro h
      obtain ⟨⟨c,d⟩,cd,rfl⟩ := mem_image.mp h
      exact add_mem_add (mem_product.mp cd).1 (mem_product.mp cd).2
    · intro h
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp h
      exact mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩
  rw [←im,card_image_of_injOn (mixed_injective cross cover only),card_product]

theorem root_card_sum (A : Finset (ZMod 2 × V)) :
    A.card=(rows A 0).card+(rows A 1).card := by
  have h := pack_card (rows A)
  rw [pack_rows] at h
  have bits : (univ : Finset (ZMod 2))={0,1} := by decide
  simpa [bits,zero_ne_one] using h

theorem root_card_product {B : Finset V} {u : V} (hu : u≠0) (only : B+B=univ.erase u)
    {A : Finset (ZMod 2 × V)} (root : A+A=modified B) :
    (rows A 0).card*(rows A 1).card=B.card := by
  obtain ⟨cross,cover⟩ := root_rows B u hu only A root
  exact direct_product_card cross cover only

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.mixed_injective
#print axioms Green51OneHoleRoots.direct_product_card
#print axioms Green51OneHoleRoots.root_card_sum
#print axioms Green51OneHoleRoots.root_card_product
