import CunninghamJonesWildFactorBound
import CunninghamJonesNearSquareCutoff

/-! A single odd-part order certificate pays for every degree in its dyadic tower. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Polynomial
open scoped Classical Polynomial
noncomputable section

def positiveNearSquareDegree (j : ℕ) : Prop :=
  0<j ∧ (14*(layerCost j+2))^2≤2^(degreeLossExponent j)*j

theorem wild_tower_cost {d : ℕ} (odd : Odd d) (cert : oddOrderCertificate d)
    (h : ℕ) : positiveNearSquareDegree (2^h*d) := by
  obtain ⟨B,r,ord,tau,exp⟩ := cert
  let j := 2^h*d
  let c := 1+binaryCount (X^d-1)
  let A := max d.sqrt c+2
  have dj : d≤j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have jp := odd.pos.trans_le dj
  have exponent := exp.trans (loss_exponent_mono dj)
  have base : (14*A)^2≤2^(B+2*r+12)*d :=
    height_square_from_order odd (Nat.add_le_add_left (odd_part_binary_count odd) 1) ord tau
  have cap : (localFactors j).card≤c+1 := by
    have val := odd_part_factor_bound odd h
    change (localFactors (2^h*d)).card≤1+binaryCount (X^d-1)+1
    omega
  have le : c≤ max d.sqrt c := le_max_right ..
  have large : 3≤A := by change 3≤ max d.sqrt c+2;have : 1≤c := Nat.le_add_right 1 _;omega
  have price : (14*(A+1))^2≤2*(14*A)^2 := by
    nlinarith only [Nat.mul_le_mul_left A large,large]
  have twice : 2*(2^(B+2*r+12)*d)≤2^(degreeLossExponent j)*j := by
    have id : 2*(2^(B+2*r+12)*d)=2^(B+2*r+13)*d := by rw [show B+2*r+13=(B+2*r+12)+1 by omega,pow_succ];ring
    rw [id]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) exponent) dj
  have f : (14*((localFactors j).card+2))^2≤2^(degreeLossExponent j)*j := by
    have a : (localFactors j).card+2≤A+1 := by dsimp [A];omega
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 14 a) 2).trans
      (price.trans ((Nat.mul_le_mul_left 2 base).trans twice))
  have s : (14*(j.sqrt+2))^2≤2^(degreeLossExponent j)*j := by
    have sp := Nat.sqrt_pos.mpr jp
    have crude := Nat.pow_le_pow_left (show j.sqrt+2≤3*j.sqrt by omega) 2
    have coeff : 1764≤2^(degreeLossExponent j) :=
      (by decide : 1764≤2^11).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have bound : (14*(j.sqrt+2))^2≤1764*j := by nlinarith only [crude,Nat.sqrt_le' j]
    exact bound.trans (Nat.mul_le_mul_right j coeff)
  refine ⟨jp,?_⟩
  change (14*(max j.sqrt (localFactors j).card+2))^2≤_
  rcases le_total j.sqrt (localFactors j).card with a|a
  · simpa only [max_eq_right a] using f
  · simpa only [max_eq_left a] using s

#print axioms wild_tower_cost
end
end CunninghamChain.JonesFactorCounting
