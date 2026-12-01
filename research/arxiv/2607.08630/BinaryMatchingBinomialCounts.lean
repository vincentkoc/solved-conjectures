import BinaryMatchingProfilePolynomial
import Mathlib.Data.Finsupp.Weight

/-! An exact finite binomial expansion for a fixed profile across independent cosets. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open MvPolynomial Finset

variable {A D : Type*} [Fintype A]

open Classical in
noncomputable def activePolynomial (w : A → D →₀ ℕ) (z : A) : MvPolynomial D ℕ :=
  localPolynomial (fun a : {x : A // x≠z} => w a.val)

theorem split_base (w : A → D →₀ ℕ) (z : A) (hz : w z=0) :
    localPolynomial w = activePolynomial w z + 1 := by
  classical
  unfold localPolynomial
  rw [Fintype.sum_eq_add_sum_subtype_ne _ z,hz,add_comm]
  simp [activePolynomial,localPolynomial]

theorem degree_obstruction (w : A → D →₀ ℕ) (z : A) (hw : ∀ x ≠ z, 4 ≤ (w x).degree)
    (u : D →₀ ℕ) (k : ℕ) (large : u.degree < 4*k) :
    coeff u ((activePolynomial w z)^k) = 0 := by
  classical
  rw [activePolynomial,profile_coefficient,card_eq_zero,eq_empty_iff_forall_notMem]
  intro f hf
  have val := congrArg Finsupp.degree (mem_filter.mp hf).2
  rw [map_sum] at val
  have lo := sum_le_sum (s:=univ) (fun i _ => hw (f i).val (f i).property)
  have : 4*k ≤ u.degree := by simpa [val,Nat.mul_comm] using lo
  omega

theorem binomial_profile (w : A → D →₀ ℕ) (z : A) (hz : w z=0)
    (hw : ∀ x ≠ z, 4 ≤ (w x).degree) (u : D →₀ ℕ) (n : ℕ) :
    coeff u ((localPolynomial w)^n) =
      ∑ j ∈ range (u.degree/4+1), n.choose j * coeff u ((activePolynomial w z)^j) := by
  classical
  let G := activePolynomial w z
  let t j := n.choose j * coeff u (G^j)
  have e : coeff u ((localPolynomial w)^n) = ∑ j ∈ range (n+1), t j := by
    rw [split_base w z hz,add_pow,coeff_sum]
    apply sum_congr rfl
    intro j _
    simp only [one_pow,mul_one]
    rw [mul_comm,← map_natCast (C : ℕ →+* MvPolynomial D ℕ),coeff_C_mul]
    rfl
  rw [e]
  change ∑ j ∈ range (n+1), t j = ∑ j ∈ range (u.degree/4+1), t j
  by_cases h : n ≤ u.degree/4
  · apply sum_subset (range_mono (by omega))
    intro j _ hn
    have hj : n<j := by simpa using hn
    simp [t,Nat.choose_eq_zero_of_lt hj]
  · symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have gt : u.degree/4 < j := by simpa using hj
    simp [t,G,degree_obstruction w z hw u j (by omega)]

#print axioms Arxiv.«2607.08630».ProfileCounts.degree_obstruction
#print axioms Arxiv.«2607.08630».ProfileCounts.binomial_profile

end Arxiv.«2607.08630».ProfileCounts
