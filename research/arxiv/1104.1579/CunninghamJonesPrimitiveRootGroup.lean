import CunninghamJonesPrimitiveRationalMap

/-! From the intermediate fields of a root extension to the primitive Galois action. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField MulAction
noncomputable section
variable {F L : Type*} [Field F] [Field L] [Algebra F L]

theorem simple_interval {K M : Type*} [Field K] [Field M] [Algebra K M]
    {A : IntermediateField K M} (cov : A ⋖ ⊤) (D : IntermediateField A M) :
    D=⊥ ∨ D=⊤ := by
  have le : A≤D.restrictScalars K := fun x hx => D.algebraMap_mem ⟨x,hx⟩
  rcases cov.wcovBy.eq_or_eq le le_top with bot | top
  · left
    apply restrictScalars_injective K
    rwa [restrictScalars_bot_eq_self]
  · exact Or.inr (restrictScalars_eq_top_iff.mp top)

theorem atom_of_root_extension {M : Type*} [Field M] [Algebra F M] {x : M}
    (ht : F⟮x⟯≠⊥) (e : L ≃ₐ[F] F⟮x⟯)
    (simple : ∀ D : IntermediateField F L, D=⊥ ∨ D=⊤) : IsAtom F⟮x⟯ := by
  let j := (F⟮x⟯).val.comp e.toAlgHom
  have image : j.fieldRange=F⟮x⟯ := by
    ext z
    change (∃ y : L, ↑(e y)=z) ↔ z∈F⟮x⟯
    exact ⟨fun ⟨y,hy⟩ => hy ▸ (e y).2, fun hz => ⟨e.symm ⟨z,hz⟩,by simp⟩⟩
  refine ⟨ht,?_⟩
  intro D lt
  have incl : D≤j.fieldRange := image ▸ lt.le
  have eq := map_comap_eq_self incl
  rcases simple (D.comap j) with hd | hd
  · simpa [hd] using eq.symm
  · rw [hd,←AlgHom.fieldRange_eq_map,image] at eq
    exact (lt.ne eq.symm).elim

theorem primitive_minpoly_action [CharZero F] (a : L) (ha : IsIntegral F a)
    (gen : F⟮a⟯=⊤) (deg : 1<(minpoly F a).natDegree)
    (simple : ∀ D : IntermediateField F L, D=⊥ ∨ D=⊤) :
    let f := minpoly F a
    IsPreprimitive f.Gal (f.rootSet f.SplittingField) := by
  let f := minpoly F a
  have irr : Irreducible f := minpoly.irreducible ha
  let : IsGalois F f.SplittingField := IsGalois.of_separable_splitting_field irr.separable
  let : IsPretransitive f.Gal (f.rootSet f.SplittingField) := by
    constructor
    intro x y
    have ex := minpoly.eq_of_irreducible irr (mem_rootSet.mp x.2).2
    have ey := minpoly.eq_of_irreducible irr (mem_rootSet.mp y.2).2
    obtain ⟨g,eq⟩ := (Normal.minpoly_eq_iff_mem_orbit f.SplittingField).mp (ey.symm.trans ex)
    exact ⟨g,Subtype.ext eq⟩
  have card := card_rootSet_eq_natDegree (K:=f.SplittingField) (Irreducible.separable irr) (SplittingField.splits f)
  let : Nontrivial (f.rootSet f.SplittingField) := Fintype.one_lt_card_iff_nontrivial.mp (card ▸ deg)
  let x : f.rootSet f.SplittingField := Classical.arbitrary _
  have root : aeval x.val f=0 := ((mem_rootSet.mp x.2).2)
  have mx : minpoly F x.val=f := (minpoly.eq_of_irreducible_of_monic irr root (minpoly.monic ha)).symm
  have xi : IsIntegral F x.val := ⟨f,minpoly.monic ha,root⟩
  have e : L ≃ₐ[F] F⟮x.val⟯ :=
    ((IntermediateField.equivOfEq gen).trans IntermediateField.topEquiv).symm |>.trans
      ((adjoinRootEquivAdjoin F ha).symm.trans ((AdjoinRoot.algEquivOfEq F _ _ mx.symm).trans
        (adjoinRootEquivAdjoin F xi)))
  have ne : F⟮x.val⟯≠⊥ := by
    intro bot
    have d := adjoin.finrank xi
    rw [bot,IntermediateField.finrank_bot,mx] at d
    exact (ne_of_gt deg) (by simpa only [f] using d.symm)
  have atom := atom_of_root_extension ne e simple
  have co := (OrderIso.isAtom_iff IsGalois.intermediateFieldEquivSubgroup _).mpr atom
  apply (isCoatom_stabilizer_iff_preprimitive f.Gal x).mp
  change IsCoatom F⟮x.val⟯.fixingSubgroup at co
  suffices eq : stabilizer f.Gal x=F⟮x.val⟯.fixingSubgroup by rwa [eq]
  ext g
  change (g • x=x) ↔ (g : f.SplittingField ≃ₐ[F] f.SplittingField)∈F⟮x.val⟯.fixingSubgroup
  refine Iff.trans ?_ (IntermediateField.mem_fixingSubgroup_iff F⟮x.val⟯ (g : f.SplittingField ≃ₐ[F] f.SplittingField)).symm
  constructor
  · intro h z hz
    apply adjoin_induction F (p:=fun v _ => g v=v) ?_ g.commutes _ _ _ hz
    · intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact congrArg Subtype.val h
    · intro v w _ _ h₁ h₂;rw [map_add,h₁,h₂]
    · intro v _ h₁;rw [map_inv₀,h₁]
    · intro v w _ _ h₁ h₂;rw [map_mul,h₁,h₂]
  · intro h
    exact Subtype.ext (h _ (mem_adjoin_simple_self F _))

#print axioms primitive_minpoly_action
end
end CunninghamChain.JonesMonodromy
