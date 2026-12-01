import CunninghamJonesJointQuadraticCharacters
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Independent discriminants supply automorphisms that flip any one
chosen quadratic resolvent while fixing all the other resolvent roots. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset JonesQuadraticShifts JonesJointFields JonesDiscriminantRank
open scoped Classical
noncomputable section

theorem resolvent_in_own_field {f : ℚ[X]} (mon : f.Monic) (pos : 0<f.natDegree) :
    ((resolver f.discr).map (algebraMap ℚ f.SplittingField)).Splits := by
  rw [map_resolver,←monic_discr_map mon pos]
  exact splits_resolver (split_discr_square (mon.map _) (SplittingField.splits f))

theorem rational_normal (p : ℚ[X]) : Normal ℚ p.SplittingField := by
  have transport (a b : Algebra ℚ p.SplittingField) :
      @IsSplittingField ℚ p.SplittingField _ _ a p → @IsSplittingField ℚ p.SplittingField _ _ b p := by
    rw [Subsingleton.elim a b];exact id
  let : IsSplittingField ℚ p.SplittingField p := transport _ _ (IsSplittingField.splittingField p)
  exact Normal.of_isSplittingField p

theorem quadratic_sign_witnesses (f : ℕ → ℚ[X]) (A : Finset ℕ)
    (mon : ∀ i∈A,(f i).Monic) (pos : ∀ i∈A,0<(f i).natDegree)
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ i∈B,(f i).discr)) :
    ∃ χ : (i : A) → (f i).Gal →* ℤˣ,(∀ i,Function.Surjective (χ i)) ∧
      Function.Surjective (MonoidHom.pi (fun i : A => (χ i).comp (Gal.restrictDvd (dvd_prod_of_mem f i.property)))) := by
  classical
  let q := fun k => resolver (f k).discr
  let P := ∏ i∈A,f i
  let Q := ∏ i∈A,q i
  let E := P.SplittingField
  have pn : P≠0 := prod_ne_zero_iff.mpr (fun i hi => (mon i hi).ne_zero)
  have qn (i : ℕ) : q i≠0 := quad_ne_zero _
  let _ : Normal ℚ E := rational_normal P
  let _ (i : A) : Normal ℚ (f i).SplittingField := rational_normal _
  let _ (i : A) : Fact (((f i).map (algebraMap ℚ E)).Splits) := ⟨(SplittingField.splits P).of_dvd
    (Polynomial.map_ne_zero pn) ((map_dvd_map' _).mpr (dvd_prod_of_mem f i.property))⟩
  let _ (i : A) : Fact (((q i).map (algebraMap ℚ (f i).SplittingField)).Splits) :=
    ⟨resolvent_in_own_field (mon i i.property) (pos i i.property)⟩
  let _ : Fact ((Q.map (algebraMap ℚ E)).Splits) := ⟨by
    rw [show Q=∏ i∈A,q i from rfl,Polynomial.map_prod]
    apply Splits.prod
    intro i hi
    rw [show q i=resolver (f i).discr from rfl,map_resolver]
    exact splits_resolver (discriminants_square_in_bank mon pos i hi)⟩
  have qc (i : A) : Nat.card (q i).Gal=2 := by
    have h := resolver_degree (A:={i.val}) (d:=fun k => (f k).discr)
      (fun B sub ne => ind B (sub.trans (singleton_subset_iff.mpr i.property)) ne)
    simpa only [prod_singleton,card_singleton,pow_one,splitting_rank_eq_card,q] using h
  let e (i : A) : (q i).Gal ≃* ℤˣ := mulEquivOfPrimeCardEq (qc i)
    (by rw [Nat.card_eq_fintype_card,Fintype.card_units_int])
  let χ (i : A) := (e i).toMonoidHom.comp (Gal.restrict (q i) (f i).SplittingField)
  let f' (i : A) := Gal.restrictDvd (dvd_prod_of_mem f i.property)
  let u := MonoidHom.pi (fun i : A => (χ i).comp (f' i))
  let v := Gal.restrict Q E
  have ontoQ : Function.Surjective v := Gal.restrict_surjective Q E
  have kernel : u.ker≤v.ker := by
    intro σ hσ
    apply restrict_one_of_fixed
    intro z
    have qne : Q≠0 := prod_ne_zero_iff.mpr (fun i _ => qn i)
    have hz := (mem_rootSet_of_ne qne).mp z.property
    change (aeval (z:E)) (∏ i∈A,q i)=0 at hz
    rw [map_prod,Finset.prod_eq_zero_iff] at hz
    obtain ⟨j,hj,root⟩ := hz
    let i : A := ⟨j,hj⟩
    have split : ((f i).map (algebraMap ℚ E)).Splits := (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero pn) ((map_dvd_map' _).mpr (dvd_prod_of_mem f i.property))
    have sign : (e i) (Gal.restrict (q i) (f i).SplittingField (f' i σ))=1 := congrFun (show u σ=1 from hσ) i
    have id : Gal.restrict (q i) (f i).SplittingField (f' i σ)=1 :=
      (e i).injective (sign.trans (map_one (e i)).symm)
    dsimp [f'] at id
    rw [Gal.restrictDvd_def,dif_neg pn] at id
    exact @fixes_intermediate_roots ℚ _ E _ _ (f i) (q i) ⟨split⟩ ⟨resolvent_in_own_field (mon i i.property) (pos i i.property)⟩ (qn _) σ id ⟨z.val,(mem_rootSet_of_ne (qn j)).mpr root⟩
  have card : Nat.card Q.Gal=Nat.card ((i : A) → ℤˣ) := by
    rw [←splitting_rank_eq_card,show Module.finrank ℚ Q.SplittingField=2^A.card from resolver_degree ind]
    simp [Nat.card_eq_fintype_card,Fintype.card_units_int]
  exact ⟨χ,fun i => (e i).surjective.comp (Gal.restrict_surjective (q i) (f i).SplittingField),
    image_full_of_kernel u v ontoQ kernel card⟩

#print axioms quadratic_sign_witnesses
end
end CunninghamChain.QuinticBanks
