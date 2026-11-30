import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-! Inverting the exponential height with its polynomial correction. -/
namespace CunninghamChain.JonesFactorCounting
open Filter

def orderHeight (k : ℕ) := (k+2)^12*2^k

def lastOrderCost (T : ℕ) := Nat.findGreatest (fun k => orderHeight k≤T) T

theorem cost_le_height (k : ℕ) : k≤orderHeight k := by
  exact (Nat.lt_two_pow_self (n:=k)).le.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem cost_le_last {k T : ℕ} (ok : orderHeight k≤T) : k≤lastOrderCost T :=
  Nat.le_findGreatest ((cost_le_height k).trans ok) ok

theorem last_cost_grows : Tendsto lastOrderCost atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (orderHeight k)] with T h
  exact cost_le_last h

theorem last_cost_paid {T : ℕ} (h : orderHeight 0≤T) :
    orderHeight (lastOrderCost T)≤T := Nat.findGreatest_spec (P:=fun k => orderHeight k≤T) (by omega : 0≤T) h

theorem log_height_bound (T : ℕ) : Nat.log 2 T+1≤14*(lastOrderCost T+2) := by
  let k := lastOrderCost T
  have inc : T<orderHeight (k+1) := Nat.lt_of_not_ge fun h => by
    have u := cost_le_last h
    change k+1≤k at u
    omega
  have a : k+3≤2^(k+2) := Nat.lt_two_pow_self (n:=k+2)
  have cap : orderHeight (k+1)≤2^(14*(k+2)) := by
    calc orderHeight (k+1) ≤ (2^(k+2))^12*2^(k+1) := by
           apply Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a _)
         _ = 2^((k+2)*12+(k+1)) := by rw [←pow_mul,←pow_add]
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases tp : T=0
  · simp [tp];omega
  have logsmall : Nat.log 2 T<14*(k+2) :=
    (Nat.log_lt_iff_lt_pow (by decide) tp).mpr (inc.trans_le cap)
  omega

#print axioms log_height_bound
end CunninghamChain.JonesFactorCounting
