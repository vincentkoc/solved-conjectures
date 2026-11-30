import CunninghamJonesRestrictionEmbedding
import CunninghamJonesLocalFactorActions
import CunninghamJonesPrivateTransposition

/-! One simple ramification point forces independence from every factor split in its completion. -/
namespace CunninghamChain.JonesJointFields
open Polynomial MulAction JonesMonodromy
open scoped Classical
noncomputable section

theorem private_inertia {F D : Type*} [Field F] [Field D] [Algebra F D] {p q : F[X]}
    (sep : p.Separable) (pn : p≠0) (qn : q≠0) (ns : ¬(p.map (algebraMap F D)).Splits)
    (sp : (q.map (algebraMap F D)).Splits) (S : Finset D) (roots : ∀ x∈S, x∈p.rootSet D)
    (sz : p.natDegree≤S.card+2) :
    ∃ g : (p*q).Gal, Gal.restrictDvd (dvd_mul_left q p) g=1 ∧
      (toPermHom p.Gal (p.rootSet p.SplittingField) (Gal.restrictDvd (dvd_mul_right p q) g)).IsSwap := by
  let f := p.map (algebraMap F D)
  let L := f.SplittingField
  have tower (u : F[X]) : u.map (algebraMap F L)=(u.map (algebraMap F D)).map (algebraMap D L) := by
    rw [IsScalarTower.algebraMap_eq F D L,←Polynomial.map_map]
  let : Fact (((p*q).map (algebraMap F L)).Splits) := ⟨by
    rw [Polynomial.map_mul,tower p,tower q];exact (SplittingField.splits f).mul (sp.map _)⟩
  obtain ⟨σ,ne⟩ := local_nontrivial (q:=f) sep.map ns
  let τ := σ.restrictScalars F
  let g := Gal.restrict (p*q) L τ
  have move : ∃ x∈p.rootSet L, σ x≠x := by
    by_contra! fixed
    apply ne
    apply Gal.ext
    intro x hx
    apply fixed
    rw [mem_rootSet_of_ne pn,←eval_map_algebraMap,tower,eval_map_algebraMap]
    exact (mem_rootSet.mp hx).2
  obtain ⟨i,hi⟩ := restriction_embedding (dvd_mul_right p q) (mul_ne_zero pn qn) τ
  obtain ⟨j,hj⟩ := restriction_embedding (dvd_mul_left q p) (mul_ne_zero pn qn) τ
  exact ⟨g,fixes_split_factor sp j σ _ hj,swap_on_ramified_factor sep i σ _ hi move S roots sz⟩

theorem disjoint_from_split_factor {F D : Type*} [Field F] [Field D] [Algebra F D] {p q : F[X]}
    (sep : p.Separable) (pn : p≠0) (qn : q≠0)
    (full : Function.Surjective (toPermHom p.Gal (p.rootSet p.SplittingField)))
    (ns : ¬(p.map (algebraMap F D)).Splits) (sp : (q.map (algebraMap F D)).Splits)
    (S : Finset D) (roots : ∀ x∈S, x∈p.rootSet D) (sz : p.natDegree≤S.card+2) :
    Function.Bijective (Gal.restrictProd p q) := by
  let f := Gal.restrictDvd (dvd_mul_right p q)
  let h := Gal.restrictDvd (dvd_mul_left q p)
  let ρ := toPermHom p.Gal (p.rootSet p.SplittingField)
  obtain ⟨g,fix,swap⟩ := private_inertia sep pn qn ns sp S roots sz
  have hh := full_product_of_private_swap (ρ.comp f) h (full.comp (Gal.restrictDvd_surjective _ (mul_ne_zero pn qn)))
    (Gal.restrictDvd_surjective _ (mul_ne_zero pn qn)) fix swap
  refine ⟨Gal.restrictProd_injective p q,?_⟩
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := hh (ρ u,v)
  change (ρ (f a),h a)=(ρ u,v) at ha
  obtain ⟨eq,snd⟩ := Prod.mk.inj ha
  refine ⟨a,Prod.ext ?_ snd⟩
  apply Gal.ext
  intro x hx
  exact congrArg Subtype.val (Equiv.congr_fun eq ⟨x,hx⟩)

#print axioms private_inertia
#print axioms disjoint_from_split_factor
end
end CunninghamChain.JonesJointFields
