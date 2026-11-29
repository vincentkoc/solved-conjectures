import Green33GolayOrdinaryNormalization

/-! The 22-element ordinary bases at order 243 form a single affine
isomorphism class. The representative is the explicitly checked ternary set. -/
namespace Green33GolayAffine
open Finset Green33ExceptionalOrder
open scoped Pointwise

def AffineImage {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]
    (B : Finset G) (C : Finset H) : Prop :=
  ∃ e : G ≃+ H, ∃ t : H,B.image (fun x=>e x+t)=C

private theorem compose {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    [DecidableEq H] [DecidableEq K] {A:Finset G} {B:Finset H} {C:Finset K}
    (ab : AffineImage A B) (bc : AffineImage B C) : AffineImage A C := by
  obtain ⟨e,s,rfl⟩:=ab
  obtain ⟨f,t,h⟩:=bc
  refine ⟨e.trans f,f s+t,?_⟩
  simpa only [image_image,Function.comp_def,map_add,AddEquiv.trans_apply,add_assoc] using h

private theorem reverse {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] {A:Finset G} {B:Finset H} (h : AffineImage A B) : AffineImage B A := by
  obtain ⟨e,t,rfl⟩:=h
  refine ⟨e.symm,-e.symm t,?_⟩
  simp [image_image,Function.comp_def,add_assoc]

/-- Even allowing arbitrary initial translates and arbitrary abelian groups,
the ordinary two-basis at the 22-label budget has one affine type. -/
theorem affine_classification {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (order : Fintype.card G=243) (D : Finset G) (cap : D.card≤22) (full : D+D=univ) :
    AffineImage D golayLabels := by
  obtain ⟨e⟩ := (exceptional_classification order).mp ⟨D,cap,full⟩
  let A : Finset V := D.image e
  have onto : A+A=univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp (show e.symm z∈D+D by rw [full];exact mem_univ _)
    refine mem_add.mpr ⟨e a,mem_image_of_mem _ ha,e b,mem_image_of_mem _ hb,?_⟩
    rw [←map_add,eq,e.apply_symm_apply]
  have small : A.card≤22 := card_image_le.trans cap
  have toA : AffineImage D A := ⟨e,0,by simp [A]⟩
  have first : AffineImage A (vectors representative) := ordinary_normal_form A small onto
  have second : AffineImage golayLabels (vectors representative) :=
    ordinary_normal_form golayLabels golay_basis.1.le golay_basis.2
  exact compose (compose toA first) (reverse second)

private theorem affine_transport_cover {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [DecidableEq U] [DecidableEq W] [Fintype U] [Fintype W] (A : Finset U)
    (fill : A+A=univ) (e : U ≃+ W) (t : W) :
    let B := A.image (fun a=>e a+t)
    B+B=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (show e.symm (z-(t+t))∈A+A by rw [fill];exact mem_univ _)
  refine mem_add.mpr ⟨e a+t,mem_image_of_mem (fun x=>e x+t) ha,
    e b+t,mem_image_of_mem (fun x=>e x+t) hb,?_⟩
  have mapped := congrArg e eq
  rw [map_add,e.apply_symm_apply] at mapped
  calc
    e a+t+(e b+t)=(e a+e b)+(t+t) := by abel
    _=z := by rw [mapped,sub_add_cancel]

/-- Equality with the ordinary full-sumset condition, in both directions. -/
theorem ordinary_basis_iff_affine {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (order : Fintype.card G=243) (D : Finset G) :
    (D.card≤22 ∧ D+D=univ) ↔ AffineImage D golayLabels := by
  constructor
  · exact fun h=>affine_classification order D h.1 h.2
  · intro h
    obtain ⟨e,t,rfl⟩ := reverse h
    exact ⟨card_image_le.trans golay_basis.1.le,affine_transport_cover _ golay_basis.2 e t⟩

#print axioms ordinary_basis_iff_affine
#print axioms affine_classification
end Green33GolayAffine
