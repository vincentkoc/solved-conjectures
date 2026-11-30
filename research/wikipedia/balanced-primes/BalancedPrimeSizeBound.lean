import BalancedPrimeCutoffs

/-! # A uniform bound for the balanced-prime count at a prime-size cutoff -/

open Finset Real Filter
namespace BalancedPrimes.WindowCount

noncomputable def countConstant (k : ℕ) : ℝ :=
  2+2*k+(3:ℝ)^(2*k-1)*(16*(2*(k:ℝ)+1))^(2*k+1)*(6*(exp 4*(4+spanPower k))^(2*k+1))

theorem scaled_bound {k H z X N : ℕ} (hk : 0<k) (hx : primeAt (N+k) ≤ X)
    (hl : 1 ≤ log (X:ℝ)) (hz : 1<z) (level : (z^(4*(2*k+1)))^4 ≤ X)
    (length : log X ≤ (16*(2*(k:ℝ)+1))*log ((z:ℝ)+1))
    (small : ((z:ℝ)+1)*(log X)^spanPower k ≤ 2*X) (hH : 0<H)
    (width : (log X)^spanPower k ≤ H) (cap : (H+1:ℝ) ≤ 3*(log X)^spanPower k)
    (loss : 1+log (max H (2*(2*k+1))+1:ℕ) ≤ (4+spanPower k)*(1+log (log X))) :
    ((indices k N).card:ℝ)*(log X)^spanPower k ≤ countConstant k*X*(1+log (log X))^(2*k+1) := by
  let a := spanPower k
  let j := 2*k-1
  let m := 2*k+1
  let L := log (X:ℝ)
  let B := 1+log L
  let P := L^a
  let Y := log ((z:ℝ)+1)
  let D := 16*(2*(k:ℝ)+1)
  let E := exp 4*(4+a)
  let T := max H (2*(2*k+1))+1
  have l1 : 1 ≤ L := hl
  have lp : 0<L := zero_lt_one.trans_le l1
  have pp : 0 ≤ P := rpow_nonneg lp.le _
  have b1 : 1 ≤ B := by dsimp [B]; linarith only [log_nonneg l1]
  have bm : 1 ≤ B^m := one_le_pow₀ b1
  have yp : 0<Y := log_pos (by exact_mod_cast (show 1<z+1 by omega))
  have dp : 0 ≤ D := by dsimp [D]; positivity
  have ep : 0 ≤ E := by dsimp [E,a,spanPower]; positivity
  have hp : 0<(H:ℝ) := by exact_mod_cast hH
  have left : (H+1:ℝ)^j*P ≤ (3:ℝ)^j*L^m := by
    have id : P^j*P=L^m := by
      change (L^a)^j*L^a=L^m
      rw [← rpow_mul_natCast lp.le,← rpow_add lp,span_identity hk,rpow_natCast]
    calc
      _ ≤ (3*P)^j*P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cap j) pp
      _ = _ := by rw [mul_pow,mul_assoc,id]
  have lpow : L^m ≤ D^m*Y^m := (pow_le_pow_left₀ lp.le length m).trans_eq (mul_pow ..)
  have tpos : 0 ≤ exp 4*(1+log (T:ℝ)) := by
    have := log_natCast_nonneg T
    positivity
  have omitted : (exp 4*(1+log (T:ℝ)))^m ≤ E^m*B^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ tpos
    dsimp only [E]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left loss (exp_pos _).le
  have rows : (((H+1:ℝ)^j*(6*(exp 4*(1+log (T:ℝ)))^m*X))/Y^m)*P ≤
      (3:ℝ)^j*D^m*(6*E^m)*X*B^m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos yp m)]
    have xnn : 0 ≤ (X:ℝ) := Nat.cast_nonneg X
    calc
      _ = ((H+1:ℝ)^j*P)*(exp 4*(1+log (T:ℝ)))^m*(6*X) := by ring
      _ ≤ ((3:ℝ)^j*(D^m*Y^m))*(E^m*B^m)*(6*X) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          (left.trans (mul_le_mul_of_nonneg_left lpow (by positivity))) omitted
          (pow_nonneg tpos _) (by positivity)) (by positivity)
      _ = _ := by ring
  have wide : (2*(k:ℝ)*X/H)*P ≤ 2*k*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left width (by positivity)
  have cnt := mul_le_mul_of_nonneg_right (finite_bound hk hH hz hx level) pp
  change ((indices k N).card:ℝ)*P ≤ (2+2*(k:ℝ)+3^j*D^m*(6*E^m))*X*B^m
  have factor := mul_le_mul_of_nonneg_left bm (by positivity : 0 ≤ (2+2*(k:ℝ))*(X:ℝ))
  change ((indices k N).card:ℝ)*P ≤
    ((z+1:ℝ)+2*k*X/H+((H+1:ℝ)^j*(6*(exp 4*(1+log (T:ℝ)))^m*X))/Y^m)*P at cnt
  change ((z:ℝ)+1)*P ≤ 2*X at small
  linarith only [cnt,small,wide,rows,factor]

theorem size_bound {k : ℕ} (hk : 0<k) :
    ∀ᶠ X : ℕ in atTop, ∀ N, primeAt (N+k) ≤ X →
      ((indices k N).card:ℝ)*(log X)^spanPower k ≤ countConstant k*X*(1+log (log X))^(2*k+1) := by
  filter_upwards [choose_sieve k,choose_span k,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with X sz sp hl N hx
  obtain ⟨z,hz,lev,lg,sm⟩ := sz
  obtain ⟨H,hH,wd,cap,loss⟩ := sp
  exact scaled_bound hk hx hl hz lev lg sm hH wd cap loss

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.scaled_bound
#print axioms BalancedPrimes.WindowCount.size_bound
