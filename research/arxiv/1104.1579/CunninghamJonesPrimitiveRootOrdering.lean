import Erdos478ResolventFrobenius
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup

/-! A separating weighted ordering generates the splitting field over its coefficient field. -/
namespace CunninghamChain.JonesOrdering
open Polynomial Finset IntermediateField Erdos478.EffectiveResolvent
noncomputable section
variable {F : Type*} [Field F] {n : ℕ}

theorem root_of_ordering {E : Type*} [Field E] (a : Fin n → E) (x : E) :
    (∏ i,(X-C (a i))).IsRoot x ↔ ∃ i, x=a i := by
  classical
  simp [IsRoot,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem ordering_generates {f : F[X]} (sep : f.Separable) (a : Fin n ↪ f.SplittingField)
    (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i)))
    (M : ℕ) (inj : Function.Injective fun σ => tag a σ (M:f.SplittingField)) :
    F⟮tag a (Equiv.refl _) (M:f.SplittingField)⟯=⊤ := by
  let E := f.SplittingField
  let : IsGalois F E := IsGalois.of_separable_splitting_field sep
  let z := tag a (Equiv.refl _) (M:E)
  let A := F⟮z⟯
  have roots (x : E) : (f.map (algebraMap F E)).IsRoot x ↔ ∃ i, x=a i :=
    fac ▸ root_of_ordering a x
  have trivial : A.fixingSubgroup=⊥ := by
    apply bot_unique
    intro σ h
    have fix := (mem_fixingSubgroup_iff A σ).mp h z (mem_adjoin_simple_self F z)
    have stable (i : Fin n) : ∃ j, σ (a i)=a j := by
      apply (roots _).mp
      have hit := ((roots _).mpr ⟨i,rfl⟩).map (f:=σ.toRingHom)
      rw [Polynomial.map_map,show σ.toRingHom.comp (algebraMap F E)=algebraMap F E from RingHom.ext σ.commutes] at hit
      exact hit
    have each := fixed_of_tag σ.toRingHom a M inj stable (Equiv.refl _) fix
    apply Subgroup.mem_bot.mpr
    apply Gal.ext
    intro x hx
    have hroot : (f.map (algebraMap F E)).IsRoot x := by
      simpa only [IsRoot,eval_map,aeval_def] using (mem_rootSet'.mp hx).2
    obtain ⟨i,rfl⟩ := (roots _).mp hroot
    exact each i
  exact (IsGalois.fixedField_fixingSubgroup A).symm.trans (by rw [trivial,fixedField_bot])

theorem ordering_minpoly_degree {f : F[X]} (sep : f.Separable) (a : Fin n ↪ f.SplittingField)
    (fac : f.map (algebraMap F f.SplittingField)=∏ i,(X-C (a i)))
    (M : ℕ) (inj : Function.Injective fun σ => tag a σ (M:f.SplittingField)) :
    (minpoly F (tag a (Equiv.refl _) (M:f.SplittingField))).natDegree =
      Module.finrank F f.SplittingField := by
  rw [←IntermediateField.adjoin.finrank (IsIntegral.of_finite F _),ordering_generates sep a fac M inj,
    IntermediateField.finrank_top']

#print axioms ordering_generates
#print axioms ordering_minpoly_degree
end
end CunninghamChain.JonesOrdering
