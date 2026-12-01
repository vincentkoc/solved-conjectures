import CunninghamJonesSquareRootAtInfinity
import CunninghamJonesIntegralSquareGaps
import CunninghamJonesShiftDiscriminantBank

/-! Every nonempty product of shifted quadratic discriminants avoids rational squares
for all large integral parameters, simultaneously over a fixed finite bank. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Finset Filter
open scoped Topology
noncomputable section

def numeratorValue (A : Finset ℕ) (u : ℕ) : ℕ := ∏ a ∈ A, (8*4^a*u+5)
def discrValue (u a : ℕ) : ℚ := (-1/3)*(8*4^a*(u:ℚ)+5)

theorem numerator_eval (A : Finset ℕ) (u : ℕ) :
    (numerator A).eval (u:ℚ)=(numeratorValue A u:ℚ) := by
  simp [numerator,numeratorValue,eval_prod,branch,scale]

theorem even_numerator_nonsquare {A : Finset ℕ} (ne : A.Nonempty) {m : ℕ} (card : A.card=2*m) :
    ∀ᶠ u : ℕ in atTop, ¬ IsSquare (numeratorValue A u:ℚ) := by
  have pos := Finset.card_pos.mpr ne
  have nz : ((8:ℚ)^m * ∏ a ∈ A,(2:ℚ)^a) ≠ 0 := mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr (by intro a _;positivity))
  obtain ⟨q,dq,_,rem⟩ := polynomial_part (show 0 < m by omega) nz
    ((degree_numerator A).trans card) (lead_even card)
  have rn := sub_ne_zero.mpr (numerator_ne_square ne q)
  filter_upwards [eventually_avoids_integer_squares rn (rem.trans_eq dq.symm)] with u avoid
  intro sq
  obtain ⟨y,hy⟩ := Rat.isSquare_natCast_iff.mp sq
  apply avoid (y:ℤ)
  rw [numerator_eval,hy]
  push_cast
  ring

theorem product_discriminants (A : Finset ℕ) (u : ℕ) :
    (∏ a ∈ A, discrValue u a)=(-1/3:ℚ)^A.card*(numeratorValue A u:ℚ) := by
  simp [discrValue,numeratorValue,Finset.prod_mul_distrib,div_pow]

theorem product_eventually_nonsquare {A : Finset ℕ} (ne : A.Nonempty) :
    ∀ᶠ u : ℕ in atTop, ¬IsSquare (∏ a ∈ A, discrValue u a) := by
  rcases Nat.even_or_odd A.card with ⟨m,hm⟩ | odd
  · have card : A.card=2*m := by omega
    filter_upwards [even_numerator_nonsquare ne card] with u nonsquare
    rintro ⟨y,hy⟩
    rw [product_discriminants,hm,pow_add] at hy
    apply nonsquare
    refine ⟨y/((-1/3:ℚ)^m),?_⟩
    field_simp
    linear_combination hy
  · apply Eventually.of_forall
    intro u sq
    have pos : 0 < (numeratorValue A u:ℚ) := by
      exact_mod_cast (Finset.prod_pos (fun a (_ : a∈A) => by positivity) : 0 < numeratorValue A u)
    have neg := mul_neg_of_neg_of_pos (odd.pow_neg (by norm_num : (-1/3:ℚ)<0)) pos
    have non := sq.nonneg
    rw [product_discriminants] at non
    exact (not_lt_of_ge non) neg

theorem simultaneous_discriminants (A : Finset ℕ) :
    ∀ᶠ u : ℕ in atTop, ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ a ∈ B, discrValue u a) := by
  have lim : ∀ᶠ u : ℕ in atTop, ∀ B ∈ A.powerset, B.Nonempty → ¬ IsSquare (∏ a ∈ B, discrValue u a) := by
    apply (eventually_all_finset A.powerset).mpr
    intro B _
    by_cases ne : B.Nonempty
    · filter_upwards [product_eventually_nonsquare ne] with u h using fun _ => h
    · exact Eventually.of_forall fun _ h => (ne h).elim
  simpa only [mem_powerset] using lim

#print axioms simultaneous_discriminants
end
end CunninghamChain.JonesQuadraticShifts
