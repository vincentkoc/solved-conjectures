import Green51SmallSampleQuotients

/-! # A small family of templates compressing every short component of a sample -/

open scoped Pointwise

open Finset Module Green53BasisHoles Green53MedianAffineBlocking
namespace Green51SharpMixedMenus
open scoped Classical Pointwise Green51PopularHyperplanes
local notation "F" => ZMod 2

noncomputable def forms {d l : ℕ} (f : Fin l → Dual F (Cube d)) : Cube d →ₗ[F] Cube l :=
  LinearMap.pi f

noncomputable def template {d l : ℕ} (r : ℕ) (f : Fin l→Dual F (Cube d)) : Finset (Cube d × Cube r) :=
  quotient_fibre (forms f) 0 ×ˢ {0}

noncomputable def catalogue (m l r : ℕ) : Finset (Finset (Cube (m+l) × Cube r)) :=
  (univ.filter fun f : Fin l→Dual F (Cube (m+l)) => Function.Surjective (forms f)).image (template r)

theorem catalogue_size (m l r : ℕ) : (catalogue m l r).card≤2^((m+l)*l) := by
  unfold catalogue
  apply card_image_le.trans
  apply (card_filter_le ..).trans_eq
  rw [card_univ,Fintype.card_fun,Green51PopularHyperplanes.dual_card,Fintype.card_fin,pow_mul]

theorem template_shape {m l r : ℕ} {A : Finset (Cube (m+l) × Cube r)} (h : A∈catalogue m l r) :
    A.card=2^m := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h
  have sur : Function.Surjective (forms f) := (mem_filter.mp hf).2
  simp [template,fibre_count (forms f) sur]

theorem compress {m l r : ℕ} (P : Finset (Cube (m+l) × Cube r)) (small : P.card≤ m) :
    ∃ A∈catalogue m l r,(P+A).card≤2^(m+r) := by
  obtain ⟨L,sur,vanish⟩ := quotient_killing P small
  let f : Fin l→Dual F (Cube (m+l)) := fun j => (LinearMap.proj j).comp L
  have eq : forms f=L := by ext x j;rfl
  have mem : template r f∈catalogue m l r := mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,eq ▸ sur⟩,rfl⟩
  refine ⟨_,mem,?_⟩
  let X := quotient_fibre L 0
  have sub : P+template r f ⊆ X ×ˢ (univ : Finset (Cube r)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    have h : forms f y.1=0 := (mem_filter.mp (mem_product.mp hy).1).2
    rw [eq] at h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by change L (x.1+y.1)=0;rw [map_add,vanish x hx,h,zero_add]⟩,mem_univ _⟩
  apply (card_le_card sub).trans_eq
  simp [X,fibre_count L sur,Cube,pow_add]

end Green51SharpMixedMenus

#print axioms Green51SharpMixedMenus.forms
#print axioms Green51SharpMixedMenus.template
#print axioms Green51SharpMixedMenus.catalogue
#print axioms Green51SharpMixedMenus.catalogue_size
#print axioms Green51SharpMixedMenus.template_shape
#print axioms Green51SharpMixedMenus.compress
