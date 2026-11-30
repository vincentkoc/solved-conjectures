import Green39CyclicBoundaryCode
import Green39ProgressionErosion

/-! # Counting prime cyclic shapes with exactly r ends -/

open Finset Green39ProgressionErosion Green39CyclicBoundaryCode Green39TemplateLossProfile
open scoped Pointwise Classical

namespace Green39CyclicEndCatalogue

theorem ends_defect {p : ℕ} (U : Finset (ZMod p)) (d : ZMod p) :
    (ends U d).card=defect U d := by
  let V := d +ᵥ U
  have translate : (ends U d).image (fun x => x+d)=V\U := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨xin,out⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_vadd_finset.mpr ⟨x,xin,by simp [vadd_eq_add,add_comm]⟩,out⟩
    · intro h
      obtain ⟨inside,out⟩ := mem_sdiff.mp h
      obtain ⟨x,hx,rfl⟩ := mem_vadd_finset.mp inside
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa [vadd_eq_add,add_comm] using out⟩,by simp [vadd_eq_add,add_comm]⟩
  have eq := congrArg card translate
  rw [card_image_of_injective _ (add_left_injective _)] at eq
  have h := card_sdiff_add_card_inter V U
  have cap : (V∩U).card=U.addConvolution (-U) d := by
    rw [inter_comm];exact card_inter_vadd ..
  rw [cap,show V.card=U.card from card_vadd_finset ..,←eq] at h
  unfold defect;omega

noncomputable def shapes {p : ℕ} [NeZero p] (d : ZMod p) (r : ℕ) : Finset (Finset (ZMod p)) :=
  univ.filter fun U => (ends U d).card=r

theorem count {p : ℕ} [Fact p.Prime] {d : ZMod p} (nz : d≠0) (r : ℕ) :
    (shapes d r).card≤2*p.choose (2*r) := by
  let V := (univ : Finset Bool) ×ˢ (univ : Finset (ZMod p)).powersetCard (2*r)
  have le : (shapes d r).card≤V.card := by
    apply card_le_card_of_injOn (fun U => code U d)
    · intro U hu
      have eq := (mem_filter.mp hu).2
      change (ends U d).card=r at eq
      apply mem_product.mpr
      refine ⟨mem_univ _,mem_powersetCard.mpr ⟨subset_univ _,?_⟩⟩
      change (boundary U d).card=2*r
      rw [size,←ends_defect,eq]
    · exact (injective nz).injOn
  simpa [V,card_powersetCard,ZMod.card] using le

#print axioms ends_defect
#print axioms count

end Green39CyclicEndCatalogue
