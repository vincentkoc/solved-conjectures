import Green39WeightedSubsetAverage

/-! # Linear identities for finite Bernoulli subset averages -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green39WeightedSubsetAverage
open scoped Classical
variable {X : Type*}

noncomputable abbrev expect (p : ℝ) (S : Finset X) (f : Finset X → ℝ) := avg p (1-p) S f

theorem expect_add (p : ℝ) (S : Finset X) (f g : Finset X → ℝ) :
    expect p S (fun A => f A+g A)=expect p S f+expect p S g := by
  simp [expect,avg,mul_add,sum_add_distrib]

theorem expect_scale (p : ℝ) (S : Finset X) (c : ℝ) (f : Finset X → ℝ) :
    expect p S (fun A => c*f A)=c*expect p S f := by
  unfold expect avg
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  ring

theorem expect_mix (p : ℝ) (S : Finset X) (a b : ℝ) (f g : Finset X → ℝ) :
    expect p S (fun A => a*f A+b*g A)=a*expect p S f+b*expect p S g := by
  rw [expect_add,expect_scale,expect_scale]

theorem expect_const (p : ℝ) (S : Finset X) (c : ℝ) :
    expect p S (fun _ => c)=c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact avg_empty ..
  | @insert x S hx ih =>
    rw [expect,avg_insert _ _ hx]
    simpa only [show (1-p)*c+p*c=c by ring] using ih

theorem expect_sum {Y : Type*} (p : ℝ) (S : Finset X) (T : Finset Y)
    (f : Y → Finset X → ℝ) :
    expect p S (fun A => ∑ i∈T, f i A)=∑ i∈T, expect p S (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [expect_const]
  | @insert i T hi ih => simpa only [sum_insert hi,expect_add,ih]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.expect_const
#print axioms Green51GrowingOmissionLaw.expect_add
#print axioms Green51GrowingOmissionLaw.expect_scale
#print axioms Green51GrowingOmissionLaw.expect_mix
#print axioms Green51GrowingOmissionLaw.expect_sum
