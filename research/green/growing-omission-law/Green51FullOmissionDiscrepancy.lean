import Green51BernoulliMarkComparison
import Green51OmissionCovarianceEstimate

/-! # Uniform discrepancy for the full labelled missing-direction set -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green53BasisHoles Real
open scoped Classical Pointwise

noncomputable def sites (n : ℕ) : Finset (Cube (n+2)) := univ.erase 0
def vacancy (n : ℕ) (p : ℝ) := (single_cell p)^(2^n)
noncomputable def hole_mean (n : ℕ) (p : ℝ) := ((sites n).card:ℝ)*vacancy n p

theorem sites_card (n : ℕ) : (sites n).card=4*2^n-1 := by
  simp [sites,Cube,Fintype.card_pi,ZMod.card,pow_add,mul_comm]

theorem omission_test_bound {n : ℕ} {p : ℝ} (pl : 0≤p) (ph : p<1)
    (F : Finset (Cube (n+2)) → ℝ) (hF : ∀ B, 0≤F B ∧ F B≤1) :
    |expect p univ (fun A => F (sites n∩omitted A))-expect (vacancy n p) (sites n) F|≤
    ((sites n).card:ℝ)*(((sites n).card:ℝ)-1)*((joint_cell p)^(2^n)-(vacancy n p)^2) := by
  obtain ⟨lo,hi⟩ := single_cell_unit pl ph.le
  apply mark_event_comparison pl ph.le (pow_nonneg lo _) (pow_le_one₀ lo hi)
    univ omitted (omission_antitone _) (sites n) _ _ F hF
  · intro i hi
    obtain ⟨j,hj,ne⟩ := exists_mem_ne (s:=sites n) (by rw [sites_card]; have := Nat.two_pow_pos n; omega) i
    exact vacancy_marginal (mem_erase.mp hi).1 (mem_erase.mp hj).1 ne.symm ph
  · intro i hi j hj ne
    exact (vacancy_covariance (mem_erase.mp hi).1 (mem_erase.mp hj).1 ne ph).le

theorem omission_exp_bound {n : ℕ} {p : ℝ} (lo : 0≤p) (hi : p≤1/2)
    (F : Finset (Cube (n+2)) → ℝ) (hF : ∀ B, 0≤F B ∧ F B≤1) :
    |expect p univ (fun A => F (sites n∩omitted A))-expect (vacancy n p) (sites n) F|≤
    (hole_mean n p)^2*(Real.exp ((2:ℝ)^n*(16*p^3))-1) := by
  let m : ℝ := (sites n).card
  have hm : 1≤ m := by
    dsimp [m]
    exact_mod_cast (show 1≤(sites n).card by rw [sites_card]; have := Nat.two_pow_pos n; omega)
  have d := aggregate_pair_bound lo hi (2^n)
  push_cast at d
  change (joint_cell p)^(2^n)-(vacancy n p)^2≤_ at d
  have z : 0≤Real.exp ((2:ℝ)^n*(16*p^3))-1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_exp (by positivity)
  calc
    _ ≤ m*(m-1)*((joint_cell p)^(2^n)-(vacancy n p)^2) := omission_test_bound lo (by linarith) F hF
    _ ≤ m*(m-1)*((vacancy n p)^2*(Real.exp ((2:ℝ)^n*(16*p^3))-1)) :=
      mul_le_mul_of_nonneg_left d (mul_nonneg (by linarith) (by linarith))
    _ ≤ _ := by
      change _≤(m*vacancy n p)^2*_
      nlinarith only [mul_nonneg (mul_nonneg (show 0≤ m by linarith) (sq_nonneg (vacancy n p))) z]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.sites_card
#print axioms Green51GrowingOmissionLaw.omission_test_bound
#print axioms Green51GrowingOmissionLaw.omission_exp_bound
