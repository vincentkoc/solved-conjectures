import Green39CompositionBlockSplit
import Mathlib.Algebra.Order.Chebyshev

/-! # Negative association across two blocks of a uniform weak composition -/

open Finset Green39CompositionPolyaStep Green39CompositionBlockSplit
open scoped Classical

namespace Green39OppositeWeightMeans

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Nonempty I] [Nonempty J]

theorem scaled (n : ℕ) (w : (I →₀ ℕ) → ℝ) :
    ((layer I n).card : ℝ)*mean n w = ∑ x ∈ layer I n, w x := by
  have hp : ((layer I n).card : ℝ) ≠ 0 := by exact_mod_cast (pos (I:=I) n).ne'
  rw [mean, mul_comm, div_mul_cancel₀ _ hp]

theorem constant (n : ℕ) : mean n (fun _ : I →₀ ℕ => (1:ℝ)) = 1 := by
  have hp : ((layer I n).card : ℝ) ≠ 0 := by exact_mod_cast (pos (I:=I) n).ne'
  simp [mean,hp]

noncomputable def localMean (w : (I →₀ ℕ) → ℝ) (x : I →₀ ℕ) := mean (∑ i, x i) w

theorem replace (n : ℕ) (w : (I →₀ ℕ) → ℝ) (v : (J →₀ ℕ) → ℝ) :
    (∑ f ∈ layer (I⊕J) n, w (split f).1 * v (split f).2) =
      ∑ f ∈ layer (I⊕J) n, localMean w (split f).1 * localMean v (split f).2 := by
  rw [integrate n (fun x y => w x * v y),
    integrate n (fun x y => localMean w x * localMean v y)]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ x ∈ layer I j, w x)*(∑ y ∈ layer J (n-j),v y) := by
      rw [sum_mul]
      simp_rw [mul_sum]
    _ = ((layer I j).card * mean j w) * ((layer J (n-j)).card * mean (n-j) v) := by
      rw [scaled,scaled]
    _ = ∑ x ∈ layer I j, ∑ y ∈ layer J (n-j), mean j w * mean (n-j) v := by
      simp [nsmul_eq_mul]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      simp [localMean, mass.mp hx, mass.mp hy]

theorem negative (n : ℕ) (w : (I →₀ ℕ) → ℝ) (v : (J →₀ ℕ) → ℝ)
    (hw : Monotone w) (hv : Monotone v) :
    ((layer (I⊕J) n).card : ℝ)*(∑ f ∈ layer (I⊕J) n,w (split f).1 * v (split f).2) ≤
      (∑ f ∈ layer (I⊕J) n,w (split f).1)*(∑ f ∈ layer (I⊕J) n,v (split f).2) := by
  have hl := replace n w (fun _ : J →₀ ℕ => (1:ℝ))
  have hr := replace n (fun _ : I →₀ ℕ => (1:ℝ)) v
  simp only [localMean,constant,mul_one,one_mul] at hl hr
  rw [replace n w v,hl,hr]
  apply AntivaryOn.card_mul_sum_le_sum_mul_sum
  intro x hx y hy hxy
  have tx := mass.mp hx
  have ty := mass.mp hy
  rw [total] at tx ty
  have rc := (mean_mono v hv).reflect_lt hxy
  apply mean_mono w hw
  dsimp [leftMass] at tx ty
  omega

#print axioms scaled
#print axioms replace
#print axioms negative

end Green39OppositeWeightMeans
