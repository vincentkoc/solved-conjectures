import CunninghamJonesQuarticBiquadratic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Normal.Basic

/-! At twelve the Galois group has four elements and every element squares to the identity. -/
namespace CunninghamChain.QuarticGalois
open Polynomial Module
noncomputable section

private theorem quadratic_upper (P : ℚ[X]) (deg : P.natDegree=2) : Nat.card P.Gal≤2 := by
  classical
  let E := P.SplittingField
  let _ : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
  have h := Nat.card_le_card_of_injective _ (Gal.galActionHom_injective P E)
  have cap : Fintype.card (P.rootSet E)≤2 := by
    rw [Set.fintypeCard_eq_ncard,←deg];exact P.ncard_rootSet_le E
  rw [Nat.card_eq_fintype_card (α:=Equiv.Perm (P.rootSet E)),Fintype.card_perm] at h
  exact h.trans (Nat.factorial_le cap)

private theorem squaring {G : Type*} [Group G] [Finite G] (cap : Nat.card G≤2) (g : G) : g^2=1 := by
  have pos : 0<Nat.card G := Nat.card_pos
  have pw := pow_card_eq_one' (x:=g)
  rcases (by omega : Nat.card G=1 ∨ Nat.card G=2) with one|two
  · rw [one,pow_one] at pw;simp [pw]
  · rwa [two] at pw

theorem twelve_group : Nat.card (quartic (12:ℚ)).Gal=4 ∧ ∀ g : (quartic (12:ℚ)).Gal, g^2=1 := by
  rw [twelve_factors]
  have ha := quadratic_upper leftFactor (by unfold leftFactor;compute_degree!)
  have hb := quadratic_upper rightFactor (by unfold rightFactor;compute_degree!)
  let r := Gal.restrictProd leftFactor rightFactor
  have inj := Gal.restrictProd_injective leftFactor rightFactor
  have cap := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod] at cap
  have gal : IsGalois ℚ (leftFactor*rightFactor).SplittingField := isGalois_iff.mpr
    ⟨inferInstance,Polynomial.SplittingField.instNormal (leftFactor*rightFactor)⟩
  have size : Nat.card (leftFactor*rightFactor).Gal=finrank ℚ (leftFactor*rightFactor).SplittingField :=
    @IsGalois.card_aut_eq_finrank ℚ _ (leftFactor*rightFactor).SplittingField _ _ _ gal
  have low := Nat.le_of_dvd (Module.finrank_pos (R:=ℚ) (M:=(leftFactor*rightFactor).SplittingField)) exceptional_degree_dvd
  refine ⟨le_antisymm (cap.trans (Nat.mul_le_mul ha hb)) (by omega),?_⟩
  intro g
  apply inj
  change r (g^2)=r 1
  rw [map_pow,map_one]
  exact Prod.ext (squaring ha (r g).1) (squaring hb (r g).2)

#print axioms twelve_group
end
end CunninghamChain.QuarticGalois
