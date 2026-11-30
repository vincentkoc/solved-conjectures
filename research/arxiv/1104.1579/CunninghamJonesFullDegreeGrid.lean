import CunninghamJonesFullDegreeCount
import CunninghamJonesLogarithmicBudget
import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's bound pays for the logarithm in the simultaneous prime-power count. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Topology Classical
noncomputable section

def gridDegree (m : ℕ) : ℕ := (2^m)^4

theorem grid_prime_count : ∀ᶠ m : ℕ in atTop, m*(gridDegree m).primeCounting ≤ gridDegree m := by
  have lt : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have grow : Tendsto (fun m : ℕ => (gridDegree m:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono (fun m => (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.le_self_pow (by decide : 4≠0) (2^m)))
    exact tendsto_id
  have ev := grow.eventually (Chebyshev.eventually_primeCounting_le lt)
  filter_upwards [ev,eventually_ge_atTop (1:ℕ)] with m h hp
  rw [Nat.floor_natCast] at h
  have four : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have lg : Real.log (gridDegree m)=4*((m:ℝ)*Real.log 2) := by simp [gridDegree,Real.log_pow]
  have ml : 0<(m:ℝ) := by positivity
  rw [lg,four,le_div_iff₀ (by positivity)] at h
  have simple : (m:ℝ)*(gridDegree m).primeCounting ≤ gridDegree m := by
    apply (le_of_mul_le_mul_right (a:=Real.log 2) _ lt)
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (gridDegree m)) lt.le]
  exact_mod_cast simple

theorem grid_weight : ∀ᶠ m : ℕ in atTop, ∀ T,
    m*(fullFailures (gridDegree m) T).card ≤ 21888*(Nat.log 2 T+1)*(gridDegree m)^3 := by
  filter_upwards [grid_prime_count] with m prime T
  let u : ℕ := 2^m
  let J := gridDegree m
  let L := Nat.log 2 T+1
  have up : 0<u := pow_pos (by decide) _
  have Jp : 0<J := pow_pos up 4
  have small : m*u^3≤J := by
    have h := Nat.mul_le_mul_right (u^3) (Nat.lt_two_pow_self (n:=m)).le
    change m*u^3≤u^4
    simpa [pow_succ u 3,Nat.mul_comm] using h
  have sides : m*(2*J.primeCounting+36*u^3)≤38*J := by
    change m*J.primeCounting≤J at prime
    nlinarith only [prime,small]
  have b := Nat.mul_le_mul_left m (full_powers_count up T)
  change m*(fullFailures J T).card ≤ m*(maskBudget J T*(2*J.primeCounting+36*u^3)) at b
  have jle : J+2≤3*J := by omega
  calc m*(fullFailures J T).card ≤ _ := b
       _ = maskBudget J T*(m*(2*J.primeCounting+36*u^3)) := by ring
       _ ≤ maskBudget J T*(38*J) := Nat.mul_le_mul_left _ sides
       _ ≤ 64*L*(3*J)^2*(38*J) := by dsimp [maskBudget,L]; gcongr
       _ = 21888*L*J^3 := by ring

def gridIndex (T k : ℕ) := Nat.log 2 T/12-k

theorem grid_height_bound (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, 2^(12*k)*(fullFailures (gridDegree (gridIndex T k)) T).card ≤ 547200*T := by
  obtain ⟨start,all⟩ := eventually_atTop.mp grid_weight
  filter_upwards [log_two_tendsto.eventually_ge_atTop (24*(start+k+2)),eventually_ge_atTop (1:ℕ)] with T big tp
  let m := gridIndex T k
  have ml : start≤ m := by dsimp [m,gridIndex];omega
  have mp : 0< m := by dsimp [m,gridIndex];omega
  have pay : Nat.log 2 T+1 ≤ 25*m := by dsimp [m,gridIndex];omega
  have exponent : 12*k+12*m≤Nat.log 2 T := by dsimp [m,gridIndex];omega
  have size : 2^(12*k)*(gridDegree m)^3 ≤ T := by
    simp only [gridDegree,←pow_mul,←pow_add]
    apply (Nat.pow_le_pow_right (by decide : 0<2) _).trans (Nat.pow_log_le_self 2 (by omega))
    omega
  let N := (fullFailures (gridDegree m) T).card
  have bound := all m ml T
  change m*N ≤ 21888*(Nat.log 2 T+1)*(gridDegree m)^3 at bound
  apply Nat.le_of_mul_le_mul_left _ mp
  calc m*(2^(12*k)*N) = 2^(12*k)*(m*N) := by ring
       _ ≤ 2^(12*k)*(21888*(25*m)*(gridDegree m)^3) := Nat.mul_le_mul_left _ (bound.trans (by gcongr))
       _ = m*(547200*(2^(12*k)*(gridDegree m)^3)) := by ring
       _ ≤ m*(547200*T) := by gcongr

#print axioms grid_prime_count
#print axioms grid_weight
#print axioms grid_height_bound
end
end CunninghamChain.JonesFactorCounting
