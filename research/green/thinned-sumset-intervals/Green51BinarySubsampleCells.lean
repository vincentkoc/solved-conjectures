import Green51SliceIntermediateValues
import Green51SliceSumsetDensity

/-! # Affine cells and the sumsets of their subsamples -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

noncomputable def split_chart (d r : ℕ) : Cube (d+r) ≃+ Cube d×Cube r :=
  (LinearEquiv.ofFinrankEq (R:=ZMod 2) (Cube (d+r)) (Cube d×Cube r) (by simp [Cube,Module.finrank_prod])).toAddEquiv

noncomputable def address {d r : ℕ} (c : Cube r) (v : Cube d) := (split_chart d r).symm (v,c)
noncomputable def lift_cell {d r : ℕ} (c : Cube r) (B : Finset (Cube d)) := B.image (address c)
noncomputable def cell (d : ℕ) {r : ℕ} (c : Cube r) := lift_cell c (univ : Finset (Cube d))

theorem cell_lift_card {d r : ℕ} (c : Cube r) (B : Finset (Cube d)) : (lift_cell c B).card=B.card := by
  apply card_image_of_injective
  intro v w h
  exact congrArg Prod.fst ((split_chart d r).symm.injective h)

theorem lift_injective {d r : ℕ} (c : Cube r) : Function.Injective (lift_cell (d:=d) c) := by
  apply Finset.image_injective
  intro v w h
  exact congrArg Prod.fst ((split_chart d r).symm.injective h)

theorem cell_card (d : ℕ) {r : ℕ} (c : Cube r) : (cell d c).card=2^d := by
  simp [cell,cell_lift_card,Cube,Fintype.card_pi]

theorem lifted_sums {d r : ℕ} (c : Cube r) (B : Finset (Cube d)) :
    lift_cell c B+lift_cell c B=lift_cell (0:Cube r) (B+B) := by
  have add (x y : Cube d) : address c x+address c y=address (0:Cube r) (x+y) := by
    unfold address
    rw [←map_add]
    congr 1
    exact Prod.ext rfl (ZModModule.add_self c)
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,add_mem_add hu hv,(add u v).symm⟩
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw
    exact mem_add.mpr ⟨_,mem_image.mpr ⟨_,hx,rfl⟩,_,mem_image.mpr ⟨_,hy,rfl⟩,add x y⟩

theorem lift_preimage {d r : ℕ} {c : Cube r} {B : Finset (Cube (d+r))} (inc : B⊆cell d c) :
    ∃ S : Finset (Cube d),lift_cell c S=B := by
  classical
  refine ⟨univ.filter (fun v => address c v∈B),?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hv).2
  · intro h
    obtain ⟨v,_,eq⟩ := mem_image.mp (inc h)
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,eq ▸ h⟩,eq⟩

theorem cell_characterization {d r : ℕ} (x : Cube (d+r)) (c : Cube r) :
    x∈cell d c ↔ ((split_chart d r) x).2=c := by
  classical
  constructor
  · intro hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    simp [address]
  · intro hc
    refine mem_image.mpr ⟨((split_chart d r) x).1,mem_univ _,?_⟩
    apply (split_chart d r).injective
    simp only [address,AddEquiv.apply_symm_apply]
    exact Prod.ext rfl hc.symm

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.split_chart
#print axioms Green51ThinnedSumsetInterval.address
#print axioms Green51ThinnedSumsetInterval.lift_cell
#print axioms Green51ThinnedSumsetInterval.cell
#print axioms Green51ThinnedSumsetInterval.cell_lift_card
#print axioms Green51ThinnedSumsetInterval.lift_injective
#print axioms Green51ThinnedSumsetInterval.cell_card
#print axioms Green51ThinnedSumsetInterval.lifted_sums
#print axioms Green51ThinnedSumsetInterval.lift_preimage
#print axioms Green51ThinnedSumsetInterval.cell_characterization
