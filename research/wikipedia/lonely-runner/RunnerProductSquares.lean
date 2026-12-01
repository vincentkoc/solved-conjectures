import RunnerFourierBox

/-! Parseval for products of one-variable polynomials sampled along integer runner speeds. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset MeasureTheory
open scoped ComplexConjugate

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

noncomputable def poly (J : Finset ℤ) (c : ℤ → ℝ) (v : ℤ) (t : Circle) : ℂ :=
  ∑ j∈J,(c j:ℂ)*fourier (j*v) t

theorem square_poly (J : Finset ℤ) (c : ℤ → ℝ) (v : ℤ) (t : Circle) :
    (‖poly J c v t‖^2:ℝ) =
      (∑ p∈J ×ˢ J,(c p.1:ℂ)*c p.2*fourier ((p.1-p.2)*v) t : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum]
  simp_rw [map_mul,Complex.conj_ofReal,← fourier_neg]
  rw [sum_mul_sum,Finset.sum_product]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sub_mul,sub_eq_add_neg,fourier_add]
  ring

theorem diagonal_coeff (J : Finset ℤ) (c : ℤ → ℝ) :
    (∑ p∈J ×ˢ J with p.1-p.2=0,(c p.1:ℂ)*c p.2) =
      ∑ i∈J,((c i)^2:ℝ) := by
  classical
  rw [sum_filter,Finset.sum_product]
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single i]
  · simp [pow_two]
  · intro j _ hj
    simp [sub_ne_zero.mpr hj.symm]
  · simp [hi]

theorem product_mean_squares {k : ℕ} (v : Fin k → ℤ) (B : Finset ℤ) (h0 : 0∈B)
    (hfree : ∀ a : Fin k → ℤ, (∀ i,a i∈B) → (∑ i,a i*v i)=0 → a=0)
    (J : Fin k → Finset ℤ) (hb : ∀ i, ∀ m ∈ J i, ∀ n ∈ J i, m-n∈B)
    (c : Fin k → ℤ → ℝ) :
    (∫ t : Circle, ∏ i, ‖poly (J i) (c i) (v i) t‖^2 ∂AddCircle.haarAddCircle)=
      ∏ i,∑ j∈J i,(c i j)^2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_prod]
  simp_rw [square_poly]
  have h := labelled_mean v B h0 hfree (fun i => J i ×ˢ J i)
    (fun _ p => p.1-p.2)
    (fun i p hp => hb i p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun i p => (c i p.1:ℂ)*c i p.2)
  exact h.trans (prod_congr rfl fun i _ => diagonal_coeff (J i) (c i))

#print axioms LonelyRunnerConjecture.HalfScale.product_mean_squares

end LonelyRunnerConjecture.HalfScale
