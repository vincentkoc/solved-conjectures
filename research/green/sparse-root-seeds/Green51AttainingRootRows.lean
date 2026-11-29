import Green51PartialGraphRootWitness
import Green51RootCardTransport

/-! # Rows attaining the smaller-root size bound and transport between binary spaces -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51OneHoleRoots Green51ExceptionalRoots Green51BoundaryPairs Green51HyperplaneRoots
open scoped Classical Pointwise
variable {W V K : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
variable [AddCommGroup K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]

noncomputable def attainingRows (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V] (d : ℕ) :
    Finset (Finset V) := (irregularRows V (4*d)).filter fun B =>
      ∃ A : Finset (ZMod 2×V), A+A=modified B ∧ A.card=d+4

theorem attaining_subset (d : ℕ) : attainingRows V d ⊆ irregularRows V (4*d) :=
  filter_subset _ _

theorem four_attaining (S : Finset W) (f : W→V) (hs : 1 < S.card) (good : CompleteOn S f)
    {C : Finset V} {u : V} (hc : C.card=4) (zero : (0:V)∈C) (nz : u≠0) (only : C+C=univ.erase u) :
    originRow W C+partialGraph S f ∈ attainingRows (W×V) S.card := by
  obtain ⟨_,root,_,alt⟩ := partial_root S f (card_pos.mp (by omega)) good zero nz only
  exact mem_filter.mpr ⟨four_irregular S f hs good hc zero nz only,_,root,by rwa [hc,Nat.add_comm] at alt⟩

theorem attaining_transport_le (e : V ≃+ K) {d : ℕ} (hd : 0 < d) (large : 1 < Fintype.card V) :
    (attainingRows V d).card ≤ (attainingRows K d).card := by
  apply card_le_card_of_injOn (fun B : Finset V => B.image e) _ (image_injective e.injective).injOn
  intro B hb
  obtain ⟨irr,A,sq,sz⟩ := mem_filter.mp hb
  obtain ⟨one,P,ps,pn⟩ := mem_filter.mp irr
  obtain ⟨bc,u,nu,hole⟩ := unique_rows_data (by omega : 0 < 4*d) large B one
  have hole' : B.image e+B.image e=univ.erase (e u) := by
    rw [←image_add,hole,image_erase e.injective,image_univ_of_surjective e.surjective]
  have member := one_hole_mem (e.map_ne_zero_iff.mpr nu) hole'
  rw [card_image_of_injective _ e.injective,bc] at member
  let g := (AddEquiv.refl (ZMod 2)).prodCongr e
  have sq' : A.image g+A.image g=modified (B.image e) := by
    rw [←image_add,sq]; exact image_root_slab e B
  have sz' : (A.image g).card=d+4 := by rwa [card_image_of_injective _ g.injective]
  have sp : P.image g+P.image g=modified (B.image e) := by rw [←image_add,ps]; exact image_root_slab e B
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨member,P.image g,sp,?_⟩,_,sq',sz'⟩
  intro big
  have t := (mem_filter.mp big).2.2
  rw [card_image_of_injective _ g.injective,card_image_of_injective _ e.injective] at t
  exact pn (mem_filter.mpr ⟨mem_univ _,ps,t⟩)

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.attainingRows
#print axioms Green51SparseRootExamples.attaining_subset
#print axioms Green51SparseRootExamples.four_attaining
#print axioms Green51SparseRootExamples.attaining_transport_le
