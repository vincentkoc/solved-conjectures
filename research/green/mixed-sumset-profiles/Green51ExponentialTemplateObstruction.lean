import Green51AdaptiveTemplateHyperplanes

/-! # An exponential menu of subspaces that confines every sample sumset -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51CrossSumProfiles
open scoped Classical Pointwise Green51PopularHyperplanes
local notation "F" => ZMod 2

noncomputable def kernel_template {b : ℕ} (r : ℕ) (f : Dual F (Cube (b+1))) : Finset (Cube (b+1) × Cube r) :=
  zero_set f ×ˢ {0}

noncomputable def template_menu (b r : ℕ) : Finset (Finset (Cube (b+1) × Cube r)) :=
  ((univ : Finset (Dual F (Cube (b+1)))).erase 0).image (kernel_template r)

theorem menu_card (b r : ℕ) : (template_menu b r).card<2^(b+1) := by
  have cap := card_image_le (s:=(univ : Finset (Dual F (Cube (b+1)))).erase 0) (f:=kernel_template r)
  have old := card_erase_add_one (mem_univ (0 : Dual F (Cube (b+1))))
  rw [card_univ,Green51PopularHyperplanes.dual_card] at old
  unfold template_menu
  omega

theorem template_size {b r : ℕ} {A : Finset (Cube (b+1) × Cube r)} (mem : A∈template_menu b r) :
    A.card=2^b := by
  obtain ⟨f,live,rfl⟩ := mem_image.mp mem
  simp [kernel_template,zero_card (ne_of_mem_erase live)]

theorem obstruct_sample {b r : ℕ} (B : Finset (Cube (b+1) × Cube r)) (sz : B.card≤b) :
    ∃ A∈template_menu b r,2*(B+A).card≤Fintype.card (Cube (b+1) × Cube r) := by
  obtain ⟨f,nz,hf⟩ := annihilate_sample B sz
  refine ⟨kernel_template r f,mem_image.mpr ⟨f,mem_erase.mpr ⟨nz,mem_univ _⟩,rfl⟩,?_⟩
  have inc : B+kernel_template r f ⊆ zero_set f ×ˢ (univ : Finset (Cube r)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    have yzero := (mem_filter.mp (mem_product.mp hy).1).2
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨mem_univ _,by change f (x.1+y.1)=0;rw [map_add,hf x hx,yzero,zero_add]⟩,mem_univ _⟩
  have count := card_le_card inc
  rw [card_product,zero_card nz,card_univ] at count
  calc _ ≤ 2*(2^b*Fintype.card (Cube r)) := Nat.mul_le_mul_left _ count
       _ = _ := by simp [Cube,pow_succ];ring

theorem critical_counterexample (r : ℕ) :
    let b := 2^(r+1)
    let G := Cube (b+1) × Cube r
    ∃ D : Finset (Finset G),D.card<2^(b+1) ∧ (∀ A∈D,A.card*b=Fintype.card G) ∧
      ∀ B : Finset G,B.card=b → ∃ A∈D,2*(B+A).card≤Fintype.card G := by
  dsimp only
  refine ⟨template_menu _ r,menu_card ..,?_,fun B eq => obstruct_sample B eq.le⟩
  intro A ha
  rw [template_size ha]
  simp [Cube,pow_succ];ring

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.kernel_template
#print axioms Green51CrossSumProfiles.template_menu
#print axioms Green51CrossSumProfiles.menu_card
#print axioms Green51CrossSumProfiles.template_size
#print axioms Green51CrossSumProfiles.obstruct_sample
#print axioms Green51CrossSumProfiles.critical_counterexample
