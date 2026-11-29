import Green51DenseAlternativeRows

/-! # Invariance of nonmaximum root counts under additive equivalence -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Green51HyperplaneRoots Finset
open scoped Classical Pointwise
variable {V K : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

omit [Module (ZMod 2) V] [Module (ZMod 2) K] [Fintype V] [Fintype K] [DecidableEq V] in
theorem image_member (e : V ≃+ K) (B : Finset V) (x : V) : e x∈B.image e ↔ x∈B := by
  constructor
  · rintro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    exact e.injective eq ▸ hy
  · exact mem_image_of_mem _

theorem image_root_slab (e : V ≃+ K) (B : Finset V) :
    let f := (AddEquiv.refl (ZMod 2)).prodCongr e
    (modified B).image f = modified (B.image e) := by
  dsimp only
  let f := (AddEquiv.refl (ZMod 2)).prodCongr e
  have eq : (slab {0} B).image f=slab {0} (B.image e) := by
    ext ⟨b,y⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    change f (b,x)∈(slab {0} B).image f ↔ (b,e x)∈slab {0} (B.image e)
    simp only [image_member,slab,pack_mem]
    by_cases h : b=0
    · simp [h]
    · simp only [if_neg h,image_member]
  change ((slab {0} B)+(slab {0} B)).image f=_
  rw [image_add,eq]
  rfl

theorem irregular_transport_le (g : V ≃+ K) {k : ℕ} (hk : 0 < k) (big : 1 < Fintype.card V) :
    (irregularRows V k).card≤(irregularRows K k).card := by
  apply card_le_card_of_injOn (fun B : Finset V => B.image g) _ (image_injective g.injective).injOn
  intro B hb
  obtain ⟨one,A,square,other⟩ := mem_filter.mp hb
  obtain ⟨sz,u,nu,hole⟩ := unique_rows_data hk big B one
  have hole' : B.image g+B.image g=univ.erase (g u) := by
    rw [←image_add,hole,image_erase g.injective,image_univ_of_surjective g.surjective]
  have br := one_hole_mem (g.map_ne_zero_iff.mpr nu) hole'
  rw [card_image_of_injective _ g.injective,sz] at br
  let f := (AddEquiv.refl (ZMod 2)).prodCongr g
  have sq' : A.image f+A.image f=modified (B.image g) := by
    rw [←image_add,square]; exact image_root_slab g B
  refine mem_filter.mpr ⟨br,A.image f,sq',?_⟩
  intro largest
  have z := (mem_filter.mp largest).2.2
  rw [card_image_of_injective _ f.injective,card_image_of_injective _ g.injective] at z
  exact other (mem_filter.mpr ⟨mem_univ _,square,z⟩)

theorem irregular_transport (e : V ≃+ K) {k : ℕ} (hk : 0< k) (large : 1< Fintype.card V) :
    (irregularRows V k).card=(irregularRows K k).card := by
  exact le_antisymm (irregular_transport_le e hk large)
    (irregular_transport_le e.symm hk ((Fintype.card_congr e.toEquiv) ▸ large))

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.image_member
#print axioms Green51ExceptionalRoots.image_root_slab
#print axioms Green51ExceptionalRoots.irregular_transport_le
#print axioms Green51ExceptionalRoots.irregular_transport
