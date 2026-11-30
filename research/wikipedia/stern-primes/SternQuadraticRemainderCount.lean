import SternAlmostPrimeWitnesses
import SternMertensProduct
import SternQuadraticEulerProduct

/-! # A dimension-two lower bound for positive original Stern parameters -/

open Finset Real CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

theorem dimension_two_mass (q J : ℕ) :
    (exp (-4)/(1+log (level 4 J+1:ℕ)))^2/2 ≤ ∏ i : Fin J, localMass q i := by
  let Z := level 4 J
  have hZ : 2≤Z+1 := by have := (scale_bounds J).2.2; dsimp only [Z]; omega
  have z := prime_product_lower hZ
  have pos : 0<1+log (Z+1:ℕ) := by linarith only [log_natCast_nonneg (Z+1)]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (exp_pos _).le pos.le) z 2)
    (by norm_num)).trans (band_product q J)

theorem original_log_squared {q : ℕ} (hq : q.Prime) (large : 144*(4^1024)^2≤q) :
    sqrt q * exp (-8) ≤ 192*(1+log q)^2*(witnesses q).card := by
  obtain ⟨J,hN,hu⟩ := parameter_scale large
  let Z := level 4 J
  let N := height q
  let L := 1+log (q:ℝ)
  have four : 4 ≤ Z := (scale_bounds J).2.2
  have zN : Z ≤ N := (Nat.le_self_pow (by decide : (1024:ℕ)≠0) Z).trans hN
  have largeN : 4 ≤ N := four.trans zN
  have size : 144*N^2 ≤ q := (height_bounds q).1
  have step : Z+1 ≤ q := by
    have sq : N≤N^2 := Nat.le_self_pow (by decide) N
    omega
  have big : 4<q := by omega
  have qL : 0<L := by dsimp [L]; linarith only [log_natCast_nonneg q]
  have lz : 0<1+log (Z+1:ℕ) := by linarith only [log_natCast_nonneg (Z+1)]
  have zl : 1+log (Z+1:ℕ) ≤ L := by
    apply add_le_add_right
    exact log_le_log (by positivity) (by exact_mod_cast step)
  have frac := div_le_div_of_nonneg_left (exp_pos (-4)).le lz zl
  have prod := (div_le_div_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (exp_pos (-4)).le qL.le) frac 2) (by norm_num)).trans (dimension_two_mass q J)
  have cnt := (mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg N)).trans (mass_count q N J hN)
  have total := cnt.trans (mul_le_mul_of_nonneg_left (witness_comparison hq big hu) (by norm_num))
  have ne : (exp (-4))^2 = exp (-8) := by rw [sq,← exp_add]; norm_num
  have res : (N:ℝ)*exp (-8) ≤ 8*L^2*(witnesses q).card := by
    rw [div_pow,ne] at total
    field_simp [ne_of_gt qL] at total
    nlinarith only [total]
  have nr : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have bound : (q:ℝ) < 144*((N:ℝ)+1)^2 := by exact_mod_cast (height_bounds q).2
  have root : sqrt q ≤ 24*(N:ℝ) := by
    have sq := Real.sq_sqrt (Nat.cast_nonneg q : 0≤(q:ℝ))
    have a : (N:ℝ)+1 ≤ 2*N := by linarith
    have b := pow_le_pow_left₀ (by positivity : (0:ℝ)≤N+1) a 2
    nlinarith only [sq,bound,b,Nat.cast_nonneg (α:=ℝ) N,Real.sqrt_nonneg (q:ℝ)]
  have c := mul_le_mul_of_nonneg_right root (exp_pos (-8)).le
  change sqrt q * exp (-8) ≤ 192*L^2*(witnesses q).card
  linarith only [c,res]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.dimension_two_mass
#print axioms SternPrime.QuadraticSieve.original_log_squared
