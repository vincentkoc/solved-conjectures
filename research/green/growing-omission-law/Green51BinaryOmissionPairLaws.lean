import Green51BernoulliSquareInventory
import Green51LiteralOmissionMasks

/-! # Single and paired vacancy probabilities on the binary cube -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green53BasisHoles Green51PopularLayers
open scoped Classical Pointwise

def single_cell (p : ℝ) := (1-p^2)^2
def joint_cell (p : ℝ) := 1-4*p^2+4*p^3-p^4

theorem vacancy_marginal {n : ℕ} {a b : Cube (n+2)} (ha : a≠0) (hb : b≠0) (ne : a≠b)
    {p : ℝ} (hp : p<1) :
    expect p univ (mark omitted a)=(single_cell p)^(2^n) := by
  have form := omission_inventory ha hb ne hp 1
  rw [show (1-p)^4+4*p*(1-p)^3+
    (2+2*(1:ℝ)^2)*p^2*(1-p)^2=single_cell p by unfold single_cell; ring] at form
  simpa only [one_pow,mul_one,←omission_bit] using form

theorem vacancy_pair {n : ℕ} {a b : Cube (n+2)} (ha : a≠0) (hb : b≠0) (ne : a≠b)
    {p : ℝ} (hp : p<1) :
    expect p univ (fun A => mark omitted a A*mark omitted b A)=(joint_cell p)^(2^n) := by
  have form := omission_inventory ha hb ne hp 0
  simpa only [←omission_bit,show (1-p)^4+4*p*(1-p)^3+
    (2+2*(0:ℝ)^2)*p^2*(1-p)^2=joint_cell p by unfold joint_cell; ring] using form

theorem vacancy_covariance {n : ℕ} {a b : Cube (n+2)} (ha : a≠0) (hb : b≠0) (ne : a≠b)
    {p : ℝ} (hp : p<1) :
    cov p univ (mark omitted a) (mark omitted b)=
      (joint_cell p)^(2^n)-((single_cell p)^(2^n))^2 := by
  rw [cov,vacancy_pair ha hb ne hp,vacancy_marginal ha hb ne hp,
    vacancy_marginal hb ha ne.symm hp,pow_two]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.vacancy_marginal
#print axioms Green51GrowingOmissionLaw.vacancy_pair
#print axioms Green51GrowingOmissionLaw.vacancy_covariance
