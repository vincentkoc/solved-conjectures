import CunninghamJonesQuinticRootCriterion
import CunninghamJonesQuinticFixedPointAction

/-! The splitting field of a Jones quintic has symmetric group on four or five
letters, determined exactly by the presence of a rational root. -/
namespace CunninghamChain.QuinticRunge
open Polynomial JonesRootLifts Module
open scoped Classical
noncomputable section

theorem quintic_groups {t : ℕ} (odd : Odd t) :
    (hasRoot t 5 → Nonempty ((quintic t).Gal ≃* Equiv.Perm (Fin 4))) ∧
    (¬hasRoot t 5 → Nonempty ((quintic t).Gal ≃* Equiv.Perm (Fin 5))) := by
  classical
  let P := quintic t
  let E := P.SplittingField
  let _ : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  have sep := quintic_separable odd
  have pd := quintic_degree t
  obtain ⟨three,s,four⟩ := field_witnesses odd
  rw [←Gal.card_of_separable sep] at three
  have roots : Fintype.card (P.rootSet E)=5 :=
    (card_rootSet_eq_natDegree sep (SplittingField.splits P)).trans pd
  let h := Gal.galActionHom P E
  have inj : Function.Injective h := Gal.galActionHom_injective P E
  constructor
  · rintro ⟨x,hx⟩
    have pm : P.Monic := ((jonesSumPolynomial_shape ..).2 (by decide : 0<5)).map _
    let r : P.rootSet E := ⟨algebraMap ℚ E x,pm.mem_rootSet.mpr (by
      rw [←eval_map_algebraMap]
      exact hx.map)⟩
    let _ : Normal ℚ E := by
      have transport (a b : Algebra ℚ E) : @IsSplittingField ℚ E _ _ a P → @IsSplittingField ℚ E _ _ b P := by
        rw [Subsingleton.elim a b];exact id
      let _ : IsSplittingField ℚ E P := transport _ _ (IsSplittingField.splittingField P)
      exact Normal.of_isSplittingField P
    have fixed (g : P.Gal) : h g r=r := by
      obtain ⟨a,rfl⟩ := Gal.restrict_surjective P E g
      apply Subtype.ext
      exact (Gal.galActionHom_restrict P E a r).trans (a.commutes x)
    exact four_letters_of_fixed roots h inj r fixed three four
  · intro none
    have irr := (quintic_irreducible_iff t).mpr none
    have five := Gal.prime_degree_dvd_card irr (by rw [pd];decide)
    rw [pd] at five
    exact ⟨(MulEquiv.ofBijective h (full_five_action roots h inj three five four)).trans
      (Fintype.equivFinOfCardEq roots).permCongrHom⟩

theorem quintic_splitting_degree {t : ℕ} (odd : Odd t) :
    finrank ℚ (quintic t).SplittingField = if JonesRootLifts.hasRoot t 5 then 24 else 120 := by
  classical
  rw [←Gal.card_of_separable (quintic_separable odd)]
  split_ifs with has
  · obtain ⟨e⟩ := (quintic_groups odd).1 has
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  · obtain ⟨e⟩ := (quintic_groups odd).2 has
    rw [Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide

#print axioms quintic_groups
#print axioms quintic_splitting_degree
end
end CunninghamChain.QuinticRunge
