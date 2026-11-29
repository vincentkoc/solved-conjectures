import Green51LinearSignOrthogonality

/-! # Translation errors bound individual character coefficients and their energy -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Module
open scoped Classical
namespace Green51PopularHyperplanes

noncomputable def signOf {n : ℕ} (A : Finset (Cube n)) (x : Cube n) := phase (bit A x)

theorem sign_shift {n : ℕ} (A : Finset (Cube n)) (d : Cube n) :
    ∑ v, signOf A v * signOf A (v+d) = 2*((errors A d 1).card:ℝ)-2^n := by
  let B := errors A d 1
  have point (v : Cube n) : signOf A v*signOf A (v+d) = 2*(if v∈B then (1:ℝ) else 0)-1 := by
    change signOf A v*signOf A (v+d) = 2*(if v∈errors A d 1 then (1:ℝ) else 0)-1
    have he : v∈errors A d 1 ↔ bit A v + bit A (v+d) ≠ 1 := ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp only [he]
    by_cases a : v∈A <;> by_cases b : v+d∈A <;>
      norm_num [signOf,phase,bit,a,b,show (1:F)+1=0 by decide]
  simp_rw [point]
  simp [sum_sub_distrib,←mul_sum,B,Green50Downsets.Cube,Green53ParityThreshold.F,mul_comm]

theorem sign_correlation {n : ℕ} (f : Cube n → ℝ) (d : Cube n) :
    ∑ χ : Dual F (Cube n), (coefficient f χ)^2*phase (χ d) = (∑ v, f v*f (v+d))*2^n := by
  calc
    _ = ∑ χ : Dual F (Cube n), ∑ v, f v*(coefficient f χ*phase (χ (v+d))) := by
      apply sum_congr rfl
      intro χ _
      rw [pow_two,show coefficient f χ*coefficient f χ*phase (χ d) =
            (∑ v, f v*phase (χ v))*(coefficient f χ*phase (χ d)) by rw [←coefficient,mul_assoc]]
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro v _
      rw [map_add,phase_add]; ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [←mul_sum,inversion]
      rw [sum_mul]
      apply sum_congr rfl
      intro _ _
      ring

theorem square_mass {n : ℕ} (A : Finset (Cube n)) :
    ∑ χ : Dual F (Cube n), (coefficient (signOf A) χ)^2 = (2^n:ℝ)^2 := by
  have h := sign_correlation (signOf A) 0
  have sq (v : Cube n) : signOf A v*signOf A v=1 := by
    by_cases hv : v∈A <;> simp [signOf,bit,phase,hv]
  simpa [phase,sq,Green50Downsets.Cube,Green53ParityThreshold.F,pow_two] using h

theorem failure_mass {n : ℕ} (A : Finset (Cube n)) (d : Cube n) :
    ∑ χ ∈ univ.filter (fun χ : Dual F (Cube n) => χ d=0), (coefficient (signOf A) χ)^2 =
      (errors A d 1).card*2^n := by
  have h := sign_correlation (signOf A) d
  rw [sign_shift] at h
  have line (χ : Dual F (Cube n)) : (coefficient (signOf A) χ)^2 * phase (χ d) =
      2*(if χ d=0 then (coefficient (signOf A) χ)^2 else 0)-(coefficient (signOf A) χ)^2 := by
    by_cases hz : χ d=0 <;> simp [phase,hz] <;> ring
  simp_rw [line] at h
  rw [sum_sub_distrib,←mul_sum,square_mass] at h
  rw [sum_filter]
  nlinarith only [h]

theorem coefficient_bound {n : ℕ} (A : Finset (Cube n)) {d : Cube n} {χ : Dual F (Cube n)}
    (ann : χ d=0) : |coefficient (signOf A) χ| ≤ (errors A d 1).card := by
  let h := signOf A
  have shuffle := Equiv.sum_comp (Equiv.addRight d) (fun v => h v*phase (χ v))
  simp only [Equiv.coe_addRight,map_add,ann,add_zero] at shuffle
  have doubled : 2*coefficient h χ = ∑ v, (h v+h (v+d))*phase (χ v) := by
    simp_rw [add_mul,sum_add_distrib]
    unfold coefficient
    linear_combination -shuffle
  have point (v : Cube n) :
      |(h v+h (v+d))*phase (χ v)| ≤ 2*(if v∈errors A d 1 then (1:ℝ) else 0) := by
    have he : v∈errors A d 1 ↔ bit A v + bit A (v+d) ≠ 1 := ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp only [he]
    by_cases a : v∈A <;> by_cases b : v+d∈A <;> by_cases c : χ v=0 <;>
      norm_num [h,signOf,phase,bit,a,b,c,show (1:F)+1=0 by decide]
  have bound := (Finset.abs_sum_le_sum_abs (fun v => (h v+h (v+d))*phase (χ v)) univ).trans
    (sum_le_sum fun v _ => point v)
  rw [←doubled,abs_mul] at bound
  simp [←mul_sum] at bound
  change |coefficient h χ| ≤ _
  linarith

end Green51PopularHyperplanes

#print axioms Green51PopularHyperplanes.signOf
#print axioms Green51PopularHyperplanes.sign_shift
#print axioms Green51PopularHyperplanes.sign_correlation
#print axioms Green51PopularHyperplanes.square_mass
#print axioms Green51PopularHyperplanes.failure_mass
#print axioms Green51PopularHyperplanes.coefficient_bound
