import Green51BernoulliSubsetCalculus

/-! # Covariance against finite sums and affine combinations -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset
open scoped Classical
variable {X : Type*}

noncomputable def cov (p : ℝ) (S : Finset X) (f g : Finset X → ℝ) : ℝ :=
  expect p S (fun A => f A*g A)-expect p S f*expect p S g

theorem cov_mix (p : ℝ) (S : Finset X) (f g h : Finset X → ℝ) (a b : ℝ) :
    cov p S f (fun A => a*g A+b*h A)=a*cov p S f g+b*cov p S f h := by
  have id : (fun A => f A*(a*g A+b*h A))=(fun A => a*(f A*g A)+b*(f A*h A)) := by
    funext; ring
  rw [cov,id,expect_mix,expect_mix]
  unfold cov
  ring

theorem cov_const (p : ℝ) (S : Finset X) (f : Finset X → ℝ) (c : ℝ) :
    cov p S f (fun _ => c)=0 := by
  simp only [cov,expect_const,mul_comm (f _) c,expect_scale]
  ring

theorem cov_sum {Y : Type*} (p : ℝ) (S : Finset X) (f : Finset X → ℝ) (T : Finset Y)
    (g : Y → Finset X → ℝ) :
    cov p S f (fun A => ∑ i∈T, g i A)=∑ i∈T, cov p S f (g i) := by
  simp only [cov,mul_sum,expect_sum,sum_sub_distrib]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.cov_mix
#print axioms Green51GrowingOmissionLaw.cov_sum
#print axioms Green51GrowingOmissionLaw.cov_const
