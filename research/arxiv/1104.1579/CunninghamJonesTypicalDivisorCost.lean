import CunninghamJonesTypicalDivisorCover
import CunninghamJonesLargeDivisorLayers
import CunninghamJonesUniversalLayerWindow
import CunninghamJonesMovingOrderThreshold

/-! A large-order divisor pays for the whole Jones degree, including its remaining layers. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

theorem divisor_factor_cost {h j : ℕ} (odd : Odd j) (good : hasOrderDivisor h j) :
    2^h*(localFactors j).card≤2^h+2*j := by
  obtain ⟨q,prime,div,size,big⟩ := good
  obtain ⟨m,rfl⟩ := div
  rw [Nat.mul_comm q m] at odd ⊢
  let r := orderOf (2:ZMod q)
  have cap := Nat.mul_le_mul_left (2^h) (large_divisor_factor_count prime odd)
  have small := Nat.mul_le_mul_left m size
  have orders := (Nat.mul_le_mul_left ((m*q)/r) big).trans (Nat.div_mul_le_self (m*q) r)
  change _ ≤ 2^h*(1+m+(m*q)/r) at cap
  nlinarith only [cap,small,orders]

theorem layer_height_from_divisor {j h L t : ℕ} (odd : Odd j) (good : hasOrderDivisor h j)
    (large : 84≤L) (factor : 64*j≤L*2^h) (square : 4096*j≤L^2)
    (budget : 2^L≤t) : orderHeight (layerCost j)≤t := by
  have count := divisor_factor_cost odd good
  have root : (64*j.sqrt)^2≤L^2 := by
    calc
      _ = 4096*j.sqrt^2 := by ring
      _ ≤ 4096*j := Nat.mul_le_mul_left _ (Nat.sqrt_le' j)
      _ ≤ _ := square
  have short : 64*j.sqrt≤L := by
    by_contra! bad
    exact (not_lt.mpr root) (Nat.pow_lt_pow_left bad (by decide : 2≠0))
  have f : 14*((localFactors j).card+2)≤L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
    nlinarith only [count,factor,Nat.mul_le_mul_right (2^h) large]
  have amount : 14*(layerCost j+2)≤L := by
    unfold layerCost
    rcases le_total j.sqrt (localFactors j).card with le|le
    · simpa [max_eq_right le] using f
    · rw [max_eq_left le];omega
  exact (order_height_upper _).trans ((Nat.pow_le_pow_right (by decide) amount).trans budget)

#print axioms divisor_factor_cost
#print axioms layer_height_from_divisor
end
end CunninghamChain.JonesFactorCounting
