import CunninghamJonesDiscriminantFieldDivisor
import CunninghamJonesJointRestrictions

/-! Characters from quadratic subfields in individual splitting fields
have full joint image when their resolvents have the product degree. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset JonesJointFields JonesDiscriminantRank
open scoped Classical
noncomputable section
variable {F : Type*} [Field F]

theorem fixes_intermediate_roots {E : Type*} [Field E] [Algebra F E]
    (f q : F[X]) [Fact ((f.map (algebraMap F E)).Splits)]
    [h : Fact ((q.map (algebraMap F f.SplittingField)).Splits)] (qn : q≠0) (σ : E ≃ₐ[F] E)
    (fixed : Gal.restrict q f.SplittingField (Gal.restrict f E σ)=1) (z : q.rootSet E) : σ z=z := by
  let j := IsScalarTower.toAlgHom F f.SplittingField E
  have image := h.out.image_rootSet_of_map_ne_zero j (Polynomial.map_ne_zero qn)
  obtain ⟨z,mem⟩ := z
  change σ z=z
  rw [←image] at mem
  obtain ⟨x,hx,eq⟩ := mem
  let r : q.rootSet f.SplittingField := ⟨x,hx⟩
  have act := Gal.restrict_smul (p:=q) (Gal.restrict f E σ) r
  rw [fixed,one_smul] at act
  have comm := σ.restrictNormal_commutes f.SplittingField x
  rw [←eq]
  exact comm.symm.trans (congrArg (algebraMap f.SplittingField E) act.symm)

theorem restrict_one_of_fixed {E : Type*} [Field E] [Algebra F E] (q : F[X])
    [Fact ((q.map (algebraMap F E)).Splits)] (σ : E ≃ₐ[F] E)
    (fixes : ∀ z : q.rootSet E,σ z=z) : Gal.restrict q E σ=1 := by
  apply (Gal.galActionHom_injective q E)
  ext z
  simpa only [map_one,Equiv.Perm.one_apply] using (Gal.galActionHom_restrict q E σ z).trans (fixes z)

theorem image_full_of_kernel {G U Q : Type*} [Group G] [Group U] [Group Q]
    [Finite G] [Finite U] [Finite Q] (u : G →* U) (q : G →* Q) (surj : Function.Surjective q)
    (ker : u.ker≤q.ker) (eq : Nat.card Q=Nat.card U) : Function.Surjective u := by
  have h := Subgroup.index_antitone ker
  rw [Subgroup.index_ker,Subgroup.index_ker,MonoidHom.range_eq_top.mpr surj,Subgroup.card_top,eq] at h
  have card := (Nat.card_le_card_of_injective _ u.range.subtype_injective).antisymm h
  obtain ⟨_,onto⟩ := (Nat.bijective_iff_injective_and_card u.range.subtype).mpr ⟨u.range.subtype_injective,card⟩
  exact onto.comp u.rangeRestrict_surjective

#print axioms fixes_intermediate_roots
#print axioms image_full_of_kernel
end
end CunninghamChain.QuinticBanks
