import PowerfulOriginalFrequencies
import PowerfulVariationEstimates

/-! A moving initial segment attains the leading total-variation error. -/

set_option pp.fullNames true
open Real Finset

namespace PowerfulNumbersDensity.SquarefreeLaw

def cutoff (y : ℝ) : Set ℕ := ↑(range (⌈y^4⌉₊+1))

theorem cutoff_tail (H : CountInput) {y : ℝ} (hy : 1 ≤ y) :
    limiting (cutoff y)ᶜ ≤ 2/(A*y^2) := by
  have hy0 : 0 < y := by linarith
  have hK : 1 ≤ ⌈y^4⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  have hl := limit_tail H hK
  have hs : y^2 ≤ √(⌈y^4⌉₊:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by
      simpa [← pow_mul] using Nat.le_ceil (y^4))
  calc
    _ ≤ 2/√(⌈y^4⌉₊:ℝ)/A := hl
    _ ≤ 2/y^2/A := by
      apply div_le_div_of_nonneg_right _ (positive_A H).le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
    _ = _ := by ring

theorem cutoff_size {y : ℝ} (hy : 1 ≤ y) : ((⌈y^4⌉₊+1 : ℕ):ℝ) ≤ 3*y^4 := by
  have hy0 : 0 ≤ y := by linarith
  have h := Nat.ceil_lt_add_one (show 0 ≤ y^4 by positivity)
  have h' := one_le_pow₀ (n:=4) hy
  push_cast
  linarith

theorem scaled_approximation (H : CountInput) {C y : ℝ} (hC : 0≤C) (hy : 1≤y)
    (hcount : |(Q (y^18):ℝ)-A*y^9-B*y^6| ≤ C*y^3)
    (hsize : ((|B|+C)/A)/y^3 ≤ 1/2) :
    let D := (|B|+C)/A
    let M := 4*D/A+3/A+C/A
    |variation (y^18)+B/(A*y^3)| ≤ M/y^5 ∧
      |(observed (y^18) (cutoff y)-limiting (cutoff y))+B/(A*y^3)| ≤ M/y^5 := by
  intro D M
  have hA := positive_A H
  have hy0 : 0<y := by linarith
  have hz : 1 ≤ y^18 := one_le_pow₀ hy
  have hR := positive_Q H hz
  have hs : √(y^18) = y^9 := by
    rw [show y^18=(y^9)^2 by ring, sqrt_sq (by positivity)]
  let q := (Q (y^18):ℝ)/(A*y^9)
  have he : |(1-q)+B/(A*y^3)| ≤ C/(A*y^6) := deficit_error hA hy0 hcount
  have hd := deficit_upper hA hy hC he
  have hq : 1/2 ≤ q := by linarith
  have hr := sharp_bounds H.summable weight_nonneg (H.sum_eq ▸ hA) (show 0<√(y^18) by positivity)
    ((total_rounded H (by positivity : 0 ≤ y^18)) ▸ hR) (⌈y^4⌉₊+1)
  dsimp only at hr
  rw [← total_rounded H (by positivity), ← H.sum_eq,
      ← observed_eq H (by positivity), ← variation_eq H (by positivity),
      ← limiting_eq H, ← limiting_eq H, hs, mul_comm (y^9) A] at hr
  change 1-q - ((1-q)*limiting (cutoff y)ᶜ/q + ((⌈y^4⌉₊+1 : ℕ):ℝ)/(A*y^9)) ≤
      observed (y^18) (cutoff y)-limiting (cutoff y) ∧
    observed (y^18) (cutoff y)-limiting (cutoff y) ≤ variation (y^18) ∧ variation (y^18) ≤ 1-q at hr
  have hD : 0≤D := div_nonneg (add_nonneg (abs_nonneg _) hC) hA.le
  have ht : 0 ≤ limiting (cutoff y)ᶜ := div_nonneg (mass_nonneg weight_nonneg _) hA.le
  have hc := window_cost hA hy0 hD hq ht (cutoff_tail H hy) hd (cutoff_size hy)
  constructor
  · exact variation_error hA hy hC he (hr.1.trans hr.2.1) hr.2.2 hc hD
  · exact variation_error hA hy hC he hr.1 (hr.2.1.trans hr.2.2) hc hD

#print axioms PowerfulNumbersDensity.SquarefreeLaw.cutoff_tail
#print axioms PowerfulNumbersDensity.SquarefreeLaw.scaled_approximation

end PowerfulNumbersDensity.SquarefreeLaw
