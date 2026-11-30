import CunninghamJonesGeneratedRootFields
import CunninghamJonesDoublyTransitiveRoots

/-! Each Jones root field is primitive over the rationals and any two distinct roots
generate a field of degree n(n-1), in dyadic degree n. -/
namespace CunninghamChain.JonesRootAction
open Polynomial IntermediateField MulAction
noncomputable section

private theorem primitive_fields {F : Type*} [Field F] [CharZero F] (f : F[X]) (irr : Irreducible f)
    {n : ℕ} (deg : f.natDegree=n) (gt : 1<n)
    (doub : IsMultiplyPretransitive f.Gal (RootSpace f) 2) :
    (∀ x : RootSpace f, IsAtom (IntermediateField.adjoin F {x.val})) ∧
    (∀ xs : Fin 2 ↪ RootSpace f,
      Module.finrank F (IntermediateField.adjoin F (Set.range (fun i => (xs i).val)))=n*(n-1)) := by
  let : IsGalois F f.SplittingField := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal f }
  have card : Fintype.card (RootSpace f)=n :=
    (card_rootSet_eq_natDegree irr.separable (SplittingField.splits f)).trans deg
  let : Nontrivial (RootSpace f) := Fintype.one_lt_card_iff_nontrivial.mp (card ▸ gt)
  refine ⟨fun x => single_root_atom f x doub,fun xs => ?_⟩
  exact (pair_field_degree f xs doub).trans (congrArg (fun k : ℕ => k*(k-1)) card)

theorem dyadic_root_fields {m h : ℕ} (hm : m%4=2) (hh : 0<h) :
    let f := rationalJones m (2^h)
    (∀ x : RootSpace f, IsAtom (IntermediateField.adjoin ℚ {x.val})) ∧
    (∀ xs : Fin 2 ↪ RootSpace f,
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (fun i => (xs i).val)))=2^h*(2^h-1)) := by
  let f := rationalJones m (2^h)
  have irr : Irreducible f := dyadic_degree_irreducible hm h
  have deg : f.natDegree=2^h :=
    (((jonesSumPolynomial_shape _ _).2 (by positivity)).natDegree_map (Int.castRingHom ℚ)).trans
      (jonesSumPolynomial_shape _ _).1
  have eq : m=4*(m/4)+2 := by omega
  have doub : IsMultiplyPretransitive f.Gal (RootSpace f) 2 := by
    change IsMultiplyPretransitive (rationalJones m (2^h)).Gal (RootSpace (rationalJones m (2^h))) 2
    generalize ha : m/4=a at eq
    rw [eq]
    exact dyadic_root_action a hh
  exact primitive_fields f irr deg (one_lt_pow₀ (by decide) hh.ne') doub

theorem jones_root_fields {t h : ℕ} (odd : Odd t) (hh : 0<h) :
    let f := rationalJones (jonesConstant t) (2^h)
    (∀ x : RootSpace f, IsAtom (IntermediateField.adjoin ℚ {x.val})) ∧
    (∀ xs : Fin 2 ↪ RootSpace f,
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range (fun i => (xs i).val)))=2^h*(2^h-1)) := by
  obtain ⟨a,ha⟩ := JonesFactorCounting.jones_constant_two_mod_four odd
  apply dyadic_root_fields _ hh
  omega

#print axioms dyadic_root_fields
#print axioms jones_root_fields
end
end CunninghamChain.JonesRootAction
