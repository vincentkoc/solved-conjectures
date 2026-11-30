import CunninghamJonesIntrinsicDegreeCost
import CunninghamJonesTypicalDivisorWindow

/-! A moving near-square window in the logarithmic parameter height. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

def nearSquareCutoff (L : ℕ) := L^2/2^(degreeLossExponent (L^2))

theorem loss_exponent_mono : Monotone degreeLossExponent := by
  intro j k le
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (order_scale_mono (Nat.log_mono_right le)) _)

theorem stable_at_near_square_of_cost (G : ℕ→Prop)
    (cost : ∀ j,G j → 0<j ∧ (14*(layerCost j+2))^2≤2^(degreeLossExponent j)*j) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ∀ j : ℕ,G j →
      j≤nearSquareCutoff (Nat.log 2 t) →
      Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)))).card:ℝ)/
        (oddParameters T).card) atTop (𝓝 1) := by
  apply promote_parameter_density typical_layer_window
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t tp
  intro stable j good cut
  obtain ⟨positive,paidCost⟩ := cost j good
  apply stable j positive
  let L := Nat.log 2 t
  have jl : j≤L^2 := cut.trans (Nat.div_le_self ..)
  have budget : j*2^(degreeLossExponent (L^2))≤L^2 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp cut
  have paid : (14*(layerCost j+2))^2≤L^2 := paidCost.trans (by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (loss_exponent_mono jl))).trans budget)
  have usable : 14*(layerCost j+2)≤L := by
    by_contra! no
    exact (not_lt_of_ge paid) (Nat.pow_lt_pow_left no (by decide))
  exact (order_height_upper _).trans ((Nat.pow_le_pow_right (by decide) usable).trans (Nat.pow_log_le_self 2 (by omega : t≠0)))

theorem stable_at_near_square :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ∀ j : ℕ,nearSquareDegree j →
      j≤nearSquareCutoff (Nat.log 2 t) →
      Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)))).card:ℝ)/
        (oddParameters T).card) atTop (𝓝 1) :=
  stable_at_near_square_of_cost nearSquareDegree fun _ h => ⟨h.1.pos,h.2⟩

theorem cutoff_covers_subsquare {s : ℝ} (sub : s<2) : ∀ᶠ L : ℕ in atTop,
    ∀ j : ℕ, (j:ℝ)≤(L:ℝ)^s → j≤nearSquareCutoff L := by
  let c : ℝ := 18000000
  let δ := 2-s
  have dp : 0<δ := by dsimp [δ];linarith
  obtain ⟨K,hk⟩ := exists_nat_ge (4*c/δ)
  have kg := (div_le_iff₀ dp).mp hk
  filter_upwards [(order_scale_grows.comp log_two_tendsto).eventually_ge_atTop K,
    log_two_tendsto.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with L scale large lp
  let n := Nat.log 2 L
  let z := Nat.log 2 (L^2)
  let u := degreeOrderScale z
  have member : L≤L^2 := by nlinarith
  have nz : n≤z := Nat.log_mono_right member
  have up : K≤u := scale.trans (order_scale_mono nz)
  have zr : z≤2*n+2 := by
    have lt := Nat.lt_pow_succ_log_self (by decide : 1<2) L
    have pow := Nat.pow_lt_pow_left lt (by decide : 2≠0)
    have id : (2^(n+1))^2=(2:ℕ)^(2*n+2) := by rw [←pow_mul];congr 1;ring
    change L^2<(2^(n+1))^2 at pow
    rw [id] at pow
    exact ((Nat.log_lt_iff_lt_pow (by decide : 1<2) (by positivity : L^2≠0)).mpr pow).le
  have small : u^8≤z := (order_scale_range (by omega : 0<z)).1
  have nzr : (z:ℝ)≤4*(n:ℝ) := by exact_mod_cast (by omega : z≤4*n)
  have kp : 4*c≤(u:ℝ)*δ := kg.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr up) dp.le)
  have pay := mul_le_mul_of_nonneg_right kp (by positivity : 0≤(u:ℝ)^7)
  have sm : (u:ℝ)^8≤z := by exact_mod_cast small
  have ex : (degreeLossExponent (L^2):ℝ)≤(n:ℝ)*δ := by
    change ((18000000*u^7:ℕ):ℝ)≤_
    push_cast
    dsimp [c] at pay
    nlinarith only [pay,mul_le_mul_of_nonneg_right (sm.trans nzr) dp.le]
  have den : (2:ℝ)^degreeLossExponent (L^2)≤(L:ℝ)^δ := by
    calc _ = (2:ℝ)^(degreeLossExponent (L^2):ℝ) := (Real.rpow_natCast ..).symm
         _ ≤ (2:ℝ)^((n:ℝ)*δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ex
         _ = ((2:ℝ)^n)^δ := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
         _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : L≠0)) dp.le
  intro j bound
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  have a := mul_le_mul bound den (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [←Real.rpow_add (by exact_mod_cast lp : 0<(L:ℝ)),show s+δ=2 by dsimp [δ];ring,Real.rpow_two] at a
  exact_mod_cast a

#print axioms stable_at_near_square_of_cost
#print axioms stable_at_near_square
#print axioms cutoff_covers_subsquare
end
end CunninghamChain.JonesFactorCounting
