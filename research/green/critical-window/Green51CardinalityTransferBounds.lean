import Green51RowSizeVariance
import Green51HereditaryRowSizes

/-! # One-sided variance bounds for transferring to any prescribed row size -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem square_integral (h : ℕ) (p x a : ℝ) :
    ∑ j∈range (h+1), Green51SliceThreshold.mass h j p*(x+a*((j:ℝ)-h*p)^2)=
    x+a*((h:ℝ)*p*(1-p)) := by
  calc
    _ = x*(∑ j∈range (h+1),Green51SliceThreshold.mass h j p)+
        a*(∑ j∈range (h+1),((j:ℝ)-h*p)^2*Green51SliceThreshold.mass h j p) := by
      simp only [mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [Green51SliceThreshold.total_mass,Green51SliceThreshold.size_variance,mul_one]

theorem upper_mixture (R : Finset (Finset V)) (anti : Antitone (density R))
    (k : ℕ) {p s : ℝ} (p₀ : 0≤p) (p₁ : p≤1) (sp : 0<s)
    (high : (k:ℝ)+s ≤ (Fintype.card V:ℝ)*p) :
    mass p R ≤ density R k+(Fintype.card V:ℝ)*p/s^2 := by
  let h := Fintype.card V
  have each (j : ℕ) : density R j ≤ density R k+ (s^2)⁻¹*((j:ℝ)-(h:ℝ)*p)^2 := by
    by_cases kj : k≤j
    · exact (anti kj).trans (le_add_of_nonneg_right (by positivity))
    · have jk : (j:ℝ)≤k := by exact_mod_cast (show j≤k by omega)
      have gap : s≤(h:ℝ)*p-j := by dsimp [h]; linarith
      have sq := pow_le_pow_left₀ sp.le gap 2
      have one : 1≤((j:ℝ)-(h:ℝ)*p)^2/s^2 := (one_le_div (sq_pos_of_pos sp)).mpr (by nlinarith)
      have ok := density_bounds R k
      rw [div_eq_inv_mul] at one
      linarith [(density_bounds R j).2]
  have bound : mass p R≤density R k+(s^2)⁻¹*((h:ℝ)*p*(1-p)) := by
    rw [size_mixture,←square_integral]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (each j) (Green51SliceThreshold.mass_nonneg h j p₀ p₁)
  have var : (h:ℝ)*p*(1-p)≤(h:ℝ)*p := mul_le_of_le_one_right (by positivity) (by linarith)
  rw [div_eq_inv_mul]
  exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left var (by positivity)) _)

theorem lower_mixture (R : Finset (Finset V)) (anti : Antitone (density R))
    (k : ℕ) {p s : ℝ} (p₀ : 0≤p) (p₁ : p≤1) (sp : 0<s)
    (low : (Fintype.card V:ℝ)*p+s ≤ k) :
    density R k ≤ mass p R+(Fintype.card V:ℝ)*p/s^2 := by
  let h := Fintype.card V
  have each (j : ℕ) : density R k + (-(s^2)⁻¹)*((j:ℝ)-(h:ℝ)*p)^2 ≤ density R j := by
    by_cases jk : j≤k
    · have := anti jk
      nlinarith [mul_nonneg (by positivity : 0≤(s^2)⁻¹) (sq_nonneg ((j:ℝ)-(h:ℝ)*p))]
    · have kj : (k:ℝ)≤j := by exact_mod_cast (show k≤j by omega)
      have gap : s≤(j:ℝ)-(h:ℝ)*p := by dsimp [h]; linarith
      have sq := pow_le_pow_left₀ sp.le gap 2
      have one := (one_le_div (sq_pos_of_pos sp)).mpr sq
      rw [div_eq_inv_mul] at one
      nlinarith [(density_bounds R k).2,(density_bounds R j).1]
  have bound : density R k+(-(s^2)⁻¹)*((h:ℝ)*p*(1-p))≤mass p R := by
    rw [size_mixture,←square_integral]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (each j) (Green51SliceThreshold.mass_nonneg h j p₀ p₁)
  have var : (h:ℝ)*p*(1-p)≤(h:ℝ)*p := mul_le_of_le_one_right (by positivity) (by linarith)
  rw [div_eq_inv_mul]
  change density R k≤mass p R + (s^2)⁻¹*((h:ℝ)*p)
  nlinarith [mul_le_mul_of_nonneg_left var (by positivity : 0≤(s^2)⁻¹)]

end Green51PoissonRows

#print axioms Green51PoissonRows.square_integral
#print axioms Green51PoissonRows.upper_mixture
#print axioms Green51PoissonRows.lower_mixture
