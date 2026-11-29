import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Tactic

/-! A bounded additive doubling constant gives a finite set of translations
that covers one more summand without increasing the difference-set remainder. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem difference_growth (A : Finset G) (non : A.Nonempty) {K : ℕ}
    (small : (A+A).card≤K*A.card) (m n : ℕ) : (m • A-n • A).card≤K^(m+n)*A.card := by
  have pos : (0:ℚ≥0)<(A.card:ℚ≥0) := by exact_mod_cast card_pos.mpr non
  have rat : ((A+A).card:ℚ≥0)/A.card≤K := (div_le_iff₀ pos).mpr (by exact_mod_cast small)
  have pl := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add non A m n
  exact_mod_cast pl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rat _) (by positivity))

theorem difference_remainder_cover (A : Finset G) (non : A.Nonempty) {K : ℕ}
    (small : (A+A).card≤K*A.card) :
    ∃ F : Finset G,F.card≤K^4 ∧ A+(A-A)⊆F+(A-A) := by
  have eq : A+(A-A)+A=3 • A-1 • A := by
    simp only [one_nsmul,three_nsmul,sub_eq_add_neg]
    ac_rfl
  have count : (A+(A-A)+A).card≤K^4*A.card := eq ▸ difference_growth A non small 3 1
  obtain ⟨F,_,cap,cover⟩ := ruzsa_covering_add (A:=A+(A-A)) (K:=(K^4:ℕ)) non (by exact_mod_cast count)
  exact ⟨F,by exact_mod_cast cap,cover⟩

theorem iterate_remainder_cover (A T F : Finset G) (cover : A+T⊆F+T) (n : ℕ) :
    n • A+T⊆n • F+T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    calc
      n • A+A+T=n • A+(A+T) := add_assoc ..
      _⊆n • A+(F+T) := add_subset_add_left cover
      _=F+(n • A+T) := by ac_rfl
      _⊆F+(n • F+T) := add_subset_add_left ih
      _=n • F+F+T := by ac_rfl

#print axioms difference_growth
#print axioms difference_remainder_cover
#print axioms iterate_remainder_cover
end
end Erdos478.DoublingErasures
