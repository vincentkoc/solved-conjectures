import SubprimeTruncatedFactors

/-! # Upper tail of the total number of prime factors, counted with repetition -/

namespace Arxiv.«1207.5099».RayFixedPoints
open Finset Filter Real CarmichaelTotient.LocalMultiplicities
open scoped Topology

private theorem centered_budget {X : ℕ} (hp : 3≤X) (one : 1 ≤ log (X:ℝ)) :
    mass (smallPrimes X) ≤ 4+log 2+log (log X) := by
  have h₁ : 1≤X.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₂ : X.sqrt+1≤X := by
    have h := Nat.sqrt_le X
    by_contra! z
    have hz : X≤X.sqrt := by omega
    nlinarith [Nat.mul_self_le_mul_self hz]
  have hk := reciprocal_mass (k:=X.sqrt+1) (by omega)
  change mass (X.sqrt+1).primesBelow ≤ _
  apply hk.trans
  have b := log_le_log (show 0<((X.sqrt+1:ℕ):ℝ) by positivity) (show ((X.sqrt+1:ℕ):ℝ) ≤ (X:ℝ) by exact_mod_cast h₂)
  have pos : 0<1+log ((X.sqrt+1:ℕ):ℝ) := by have := log_natCast_nonneg (X.sqrt+1); linarith
  have ub := log_le_log pos (show 1+log ((X.sqrt+1:ℕ):ℝ) ≤ 2*log X by linarith)
  rw [log_mul (by norm_num) (by linarith)] at ub
  linarith

theorem total_upper_tail {u : ℝ} (hu : 1<u) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (((range X).filter (fun i ↦ u*log (log X) ≤ ((i+1).primeFactorsList.length:ℝ))).card:ℝ)*
        log (log X) ≤ C*X := by
  let δ := (u-1)/4
  have dp : 0<δ := by dsimp [δ]; linarith
  let Z := ∑' d : ℕ, ((d:ℝ)^2)⁻¹
  have zp : 0≤Z := tsum_nonneg fun _ ↦ by positivity
  let K := 4+log 2
  have kp : 0≤K := by dsimp [K]; have := log_nonneg (by norm_num : (1:ℝ)≤2); linarith
  let C := 2*Z/δ+(K+4)/δ^2+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have lt := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have llt := tendsto_log_atTop.comp lt
  filter_upwards [eventually_ge_atTop (3:ℕ),lt.eventually_ge_atTop 1,
    llt.eventually_ge_atTop 1,llt.eventually_ge_atTop ((K+1)/δ)] with X x3 xlog l1 room
  let L := log (log (X:ℝ))
  change 1≤L at l1
  change (K+1)/δ≤L at room
  have reserve := (div_le_iff₀ dp).mp room
  let S := smallPrimes X
  let m := mass S
  let D (i : ℕ) := ((hits S (i+1)).card:ℝ)-m
  let R (i : ℕ) := ((roots (i+1)).card:ℝ)
  let B := (range X).filter (fun i ↦ u*L≤((i+1).primeFactorsList.length:ℝ))
  have mb : m ≤ K+L := centered_budget x3 xlog
  have varianceBound : (∑ i ∈ range X, (D i)^2) ≤ (X:ℝ)*(K+L+3) := by
    have v := variance 0 X S (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)
    simp only [zero_add] at v
    have sq : (S.card:ℝ)^2 ≤ X := by exact_mod_cast
        (Nat.pow_le_pow_left (small_card X) 2).trans (Nat.sqrt_le' X)
    have MM := mul_le_mul_of_nonneg_left mb (Nat.cast_nonneg X)
    exact v.trans (by dsimp [m] at MM; nlinarith)
  have point (i : ℕ) (hi : i∈B) :
      L ≤ (2/δ)*R i + (δ^2*L)⁻¹*(D i)^2 := by
    obtain ⟨ix,large⟩ := mem_filter.mp hi
    have dis := distinct_bound (n:=i+1) (X:=X) (by omega) (by have := mem_range.mp ix; omega)
    have f : ((i+1).primeFactorsList.length:ℝ) ≤ ((hits S (i+1)).card:ℝ)+1+2*R i := by
      dsimp only [S,R]
      exact_mod_cast (total_factors_le (n:=i+1) (by omega)).trans (Nat.add_le_add_right dis _)
    have separate : δ*L ≤ 2*R i ∨ δ*L ≤ D i := by
      by_contra! h
      change u*L ≤ ((i+1).primeFactorsList.length:ℝ) at large
      change 2*R i < δ*L ∧ ((hits S (i+1)).card:ℝ)-m < δ*L at h
      have id : u*L=L+4*(δ*L) := by dsimp [δ]; ring
      linarith [h.1,h.2,mul_comm L δ]
    have rn : 0≤R i := Nat.cast_nonneg _
    rcases separate with h|h
    · have b : L ≤ (2/δ)*R i := by
        rw [div_mul_eq_mul_div,le_div_iff₀ dp]
        linarith [mul_comm δ L]
      exact b.trans (le_add_of_nonneg_right (by positivity))
    · have hsq := sq_le_sq' (by linarith [show 0≤δ*L by positivity] : -(D i)≤δ*L) h
      have b : L ≤ (δ^2*L)⁻¹*(D i)^2 := by
        rw [←div_eq_inv_mul,le_div_iff₀ (by positivity)]
        nlinarith only [hsq]
      exact b.trans (le_add_of_nonneg_left (by positivity))
  have sum := sum_le_sum point
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at sum
  have sub : B ⊆ range X := filter_subset _ _
  have rr := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ (Nat.cast_nonneg _ : 0≤R i))).trans (roots_mean X)
  have vv := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ sq_nonneg (D i))).trans varianceBound
  have vcoef : (δ^2*L)⁻¹*((X:ℝ)*(K+L+3)) ≤ ((K+4)/δ^2)*X := by
    rw [←div_eq_inv_mul,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have cap : K+L+3 ≤ (K+4)*L := by nlinarith [mul_nonneg (by linarith : 0≤K+3) (by linarith : 0≤L-1)]
    have scale := mul_le_mul_of_nonneg_left cap (show 0≤(X:ℝ)*δ^2 by positivity)
    nlinarith only [scale]
  have rr' := mul_le_mul_of_nonneg_left rr (show 0≤2/δ by positivity)
  have vv' := (mul_le_mul_of_nonneg_left vv (show 0≤(δ^2*L)⁻¹ by positivity)).trans vcoef
  change (B.card:ℝ)*L ≤ C*X
  calc
    _ ≤ _ := sum
    _ ≤ _ := add_le_add rr' vv'
    _ ≤ C*X := by
      dsimp only [C,Z]
      simp only [div_eq_mul_inv]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) X]

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.total_upper_tail
