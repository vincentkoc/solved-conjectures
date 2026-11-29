import Green53DualMomentMatching
import CunninghamProductEvenRemainder

/-! # Characteristic function and even moments of the comparison signs -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Green53SparseFrameReadings Green53WalshSyndromeCounts CunninghamChain.OrbitMoments
open scoped Classical
variable {P:Type*} [Fintype P]

theorem binary_sum {R:Type*} [AddCommMonoid R] (g:F→R) : (∑ x,g x)=g 0+g 1 := Fin.sum_univ_two g

noncomputable def step (a:ℝ) (x:F) : ℝ := a*(Green51Hadamard.sign x:ℝ)

theorem negative_balance (a:ℝ) : ∑ x:F,(1/2:ℝ)*step a x=0 := by
  rw [binary_sum]
  simp [step,Green51Hadamard.sign] <;> ring

theorem step_variance (a:ℝ) : moment (fun _:F=>(1/2:ℝ)) (step a) 2=a^2 := by
  unfold moment
  rw [binary_sum]
  simp [step,Green51Hadamard.sign] <;> ring

theorem coordinate_even (a:P→ℝ) (small:∀ p,|a p|≤1/2) (K:ℕ) :
    moment (uniformWeight P) (reading coordinateRow a) (2*K)/((2*K).factorial:ℝ)≤
    (1/2:ℝ)^(2*K)*(2*Real.exp (4*∑ p,(a p)^2)) := by
  have h := product_even_bound (fun (_:P) (_:F)=>(1/2:ℝ)) (fun p=>step (a p))
    (fun _ _=>by norm_num) (fun _=>by rw [binary_sum];norm_num) (fun p=>negative_balance (a p))
    (fun p x=>by
      by_cases eq:x=0 <;> simpa [step,Green51Hadamard.sign,eq] using small p) K
  simp_rw [step_variance] at h
  have wt : uniformWeight P=(fun x:V P=>∏ p,(fun _:F=>(1/2:ℝ)) (x p)) := by
    funext x
    simp [uniformWeight,div_pow]
  have sc : reading coordinateRow a=(fun x:V P=>∑ p,step (a p) (x p)) := by
    funext x
    simp [reading,coordinate_reading,step]
  rw [wt,sc]
  exact h

theorem coordinate_transform (a:P→ℝ) :
    transform (uniformWeight P) (reading coordinateRow a)=∏ p,(Real.cos (a p):ℂ) := by
  have one (t:ℝ) : (∑ x:F,(1/2:ℂ)*phase (step t x))=(Real.cos t:ℂ) := by
    have s0 : step t 0=t := by simp [step,Green51Hadamard.sign]
    have s1 : step t 1= -t := by simp [step,Green51Hadamard.sign]
    rw [binary_sum,s0,s1,←mul_add,phase,phase,Complex.ofReal_neg,
      show Complex.I*(t:ℂ)=(t:ℂ)*Complex.I by ring,
      show Complex.I*(-(t:ℂ))=(-(t:ℂ))*Complex.I by ring,←Complex.two_cos,Complex.ofReal_cos]
    ring
  have tensor := average_product (fun (_:P) (_:F)=>(1/2:ℂ)) (fun p x=>phase (step (a p) x))
  simp only [one] at tensor
  rw [←tensor]
  unfold transform productAverage
  apply sum_congr rfl
  intro x _
  have w : (uniformWeight P x:ℂ)=∏ _p:P,(1/2:ℂ) := by
    simp [uniformWeight,div_pow]
  rw [w]
  congr 1
  simp [reading,coordinate_reading,phase,step,Finset.mul_sum,Complex.exp_sum]

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.binary_sum
#print axioms Green53DualDistancePairs.step
#print axioms Green53DualDistancePairs.negative_balance
#print axioms Green53DualDistancePairs.step_variance
#print axioms Green53DualDistancePairs.coordinate_even
#print axioms Green53DualDistancePairs.coordinate_transform
