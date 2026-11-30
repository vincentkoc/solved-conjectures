import Green29FractionalExponentCancellation

/-! At a fixed exponent, the unrestricted root conjecture with any positive
prefactor is equivalent to its unit-prefactor fractional-cover version. -/

namespace Green29FractionalRootCriterion

open Finset Green29CartesianRootCapacity Green29FractionalTranslateCovers
  Green29ApproximateCartesianPowers
open scoped Pointwise

universe u

/-- The quantifiers and the unrestricted finite root from the pinned problem. -/
def Ordinary (C c : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
    1 ≤ K → IsApproximateSubgroup K (A : Set G) →
      ∃ S : Finset G, C*K^(-c)*(A.card:ℝ) ≤ (S.card:ℝ) ∧ S^8 ⊆ A^4

/-- The unit-prefactor conclusion for every fractional left-translate cover. -/
def Fractional (c : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
    1 ≤ K → Cover K A →
      ∃ S : Finset G, K^(-c)*(A.card:ℝ) ≤ (S.card:ℝ) ∧ S^8 ⊆ A^4

theorem fractional_of_ordinary {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ordinary : Ordinary.{u} C c) : Fractional.{u} c := by
  intro G _ _ K A hK frac
  classical
  have apos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨1,frac.identity⟩
  have cap : (A.card:ℝ) ≤ K^c*(capacity A:ℝ) := by
    apply Green29FractionalExponentCancellation.sharpen hK hC hc apos (by positivity) (A^2).card
    intro d hd
    let P := budget K (A^2).card d
    have p : 1 ≤ P := positive hK _ _
    have pos : (0:ℝ)<P := by exact_mod_cast (show 0 < P by omega)
    obtain ⟨S,lower,root⟩ := ordinary (P:ℝ) (cart d A) (by exact_mod_cast p)
      (approximate hK frac d)
    have sized : (S.card:ℝ) ≤ (capacity A:ℝ)^d := by
      exact_mod_cast (maximal root).trans_eq (capacity_cart A d)
    rw [card_cart,Nat.cast_pow] at lower
    calc
      C*(A.card:ℝ)^d = (C*(P:ℝ)^(-c)*(A.card:ℝ)^d)*(P:ℝ)^c := by
        rw [Real.rpow_neg pos.le]; field_simp
      _ ≤ ((capacity A:ℝ)^d)*(P:ℝ)^c :=
        mul_le_mul_of_nonneg_right (lower.trans sized) (Real.rpow_nonneg pos.le _)
      _ = _ := mul_comm _ _
  obtain ⟨S,sz,root⟩ := attained A
  refine ⟨S,?_,root⟩
  have kp : 0 < K := by linarith
  rw [sz,Real.rpow_neg kp.le]
  calc
    (K^c)⁻¹*(A.card:ℝ) ≤ (K^c)⁻¹*(K^c*(capacity A:ℝ)) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by field_simp

theorem ordinary_one {c : ℝ} (fractional : Fractional.{u} c) : Ordinary.{u} 1 c := by
  intro G _ _ K A hK h
  simpa only [one_mul] using fractional K A hK (of_approx h)

/-- No positive constant and no integrality gap change the admissible exponent. -/
theorem fixed_exponent {c : ℝ} (hc : 0 < c) :
    (∃ C : ℝ, 0<C ∧ Ordinary.{u} C c) ↔ Fractional.{u} c := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact fractional_of_ordinary hC hc h
  · intro h
    exact ⟨1,zero_lt_one,ordinary_one h⟩

theorem green_29_iff :
    (∃ C c : ℝ, 0<C ∧ 0<c ∧ Ordinary.{u} C c) ↔ ∃ c : ℝ, 0<c ∧ Fractional.{u} c := by
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    exact ⟨c,hc,fractional_of_ordinary hC hc h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨1,c,zero_lt_one,hc,ordinary_one h⟩

end Green29FractionalRootCriterion

#print axioms Green29FractionalRootCriterion.Ordinary
#print axioms Green29FractionalRootCriterion.Fractional
#print axioms Green29FractionalRootCriterion.fractional_of_ordinary
#print axioms Green29FractionalRootCriterion.ordinary_one
#print axioms Green29FractionalRootCriterion.fixed_exponent
#print axioms Green29FractionalRootCriterion.green_29_iff
