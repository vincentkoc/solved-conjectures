import BinaryMatchingTopProfile
import BinaryMatchingMinimumPolynomial

/-! The coefficient of the highest binomial term for prescribed even edge counts. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem base_weight (g : Pairing V) : directionProfile g g = 0 := by
  classical simp [directionProfile,moved]

theorem top_multiplicity (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0)
    (u : V →₀ ℕ) (valid : ∀ b ∈ u.support, b ≠ 0 ∧ b ≠ a) :
    let g := translate two ha
    let w := fun f : Pairing V => directionProfile f g
    coeff (4 • u) ((activePolynomial w g)^u.degree) =
      u.multinomial * (Fintype.card V / 4)^u.degree := by
  classical
  let g := translate two ha
  let w := fun f : Pairing V => directionProfile f g
  change coeff (4 • u) ((activePolynomial w g)^u.degree) = _
  have high (f : Pairing V) (hf : f≠g) : 4 ≤ (w f).degree := by
    rw [show w f=directionProfile f g from rfl,degree_profile]
    exact four_le_moved hf
  have size : (4 • u).degree=4*u.degree := by simp [map_nsmul]
  rw [top_profile w g (base_weight g) high _ _ size]
  change coeff (4 • u) ((localPolynomial (fun f : Minimum (translate two ha) =>
    directionProfile f.val (translate two ha)))^u.degree) = _
  rw [minimum_polynomial two ha,← map_pow,coeff_expand_smul 4 (by decide),
    coeff_linearCombination_X_pow_of_fintype]
  rw [if_pos (show u.sum (fun _ n => n)=u.degree from rfl)]
  congr 1
  change (∏ b ∈ u.support, colorWeight a b ^ u b) = (Fintype.card V / 4)^u.degree
  rw [Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro b hb
  simp [colorWeight,(valid b hb).1,(valid b hb).2]

#print axioms Arxiv.«2607.08630».ProfileCounts.top_multiplicity

end Arxiv.«2607.08630».ProfileCounts
