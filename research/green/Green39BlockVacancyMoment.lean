import Green39IndependentHitting

/-! # A vacancy estimate from the first two moments of a nonnegative count -/

open Finset Real Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical

namespace Green39BlockVacancyMoment

variable {X : Type*}

theorem lower (S : Finset X) (H : Finset X → ℝ) (hp : ∀ A,0≤H A)
    {s q α : ℝ} (sp : 0 ≤ s) (qp : 0≤q) (ap : 0<α)
    (second : α*avg s q S (fun A => (H A)^2) ≤ 2*avg s q S H) :
    α/2*avg s q S H ≤ avg s q S (fun A => mark (0<H A)) := by
  let f := fun A : Finset X => α*H A-(α^2/4)*(H A)^2
  have point (A : Finset X) : f A ≤ mark (0<H A) := by
    by_cases h : 0<H A
    · simp only [f,mark,if_pos h]
      nlinarith only [sq_nonneg (1-α/2*H A)]
    · have z := le_antisymm (le_of_not_gt h) (hp A)
      simp [f,mark,z]
  have av := avg_mono sp qp S (fun A _ => point A)
  have linear : avg s q S f=α*avg s q S H-(α^2/4)*avg s q S (fun A => (H A)^2) := by
    unfold avg
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    dsimp [f]
    ring
  apply le_trans _ av
  rw [linear]
  nlinarith only [mul_le_mul_of_nonneg_left second ap.le]

#print axioms lower

end Green39BlockVacancyMoment
