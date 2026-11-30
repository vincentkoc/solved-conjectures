import CunninghamJonesDivisorIndices
import CunninghamJonesUniversalLayerWindow

/-! A lower bound on the order of two modulo the whole degree controls the local height. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset
open scoped Classical
noncomputable section

theorem height_square_from_order {j B r c : ℕ} (odd : Odd j)
    (count : c≤1+j.divisors.card*(j.totient/orderOf (2:ZMod j)))
    (ord : j≤2^B*orderOf (2:ZMod j)^2) (tau : j.divisors.card≤2^r) :
    (14*(max j.sqrt c+2))^2≤2^(B+2*r+12)*j := by
  let O := orderOf (2:ZMod j)
  have op : 0<O := by
    have h := orderOf_pos (ZMod.unitOfCoprime 2 odd.coprime_two_left)
    simpa [O,←orderOf_units,ZMod.coe_unitOfCoprime] using h
  have oj : O≤j := by
    let : NeZero j := ⟨odd.pos.ne'⟩
    have val := orderOf_dvd_card (x:=ZMod.unitOfCoprime 2 odd.coprime_two_left)
    have dv : O∣j.totient := by
      simpa [O,ZMod.card_units_eq_totient,←orderOf_units,ZMod.coe_unitOfCoprime] using val
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr odd.pos) dv).trans (Nat.totient_le j)
  have one : 1≤2^r := Nat.two_pow_pos _
  have jlo : j≤2^r*j := Nat.le_mul_of_pos_left _ one
  have base := Nat.mul_le_mul_right O count
  have term : j.divisors.card*(j.totient/O)*O≤2^r*j := by
    rw [mul_assoc]
    exact Nat.mul_le_mul tau ((Nat.div_mul_le_self ..).trans (Nat.totient_le j))
  have fc : (c+2)*O≤4*(2^r*j) := by
    change c*O≤(1+j.divisors.card*(j.totient/O))*O at base
    nlinarith only [base,term,oj.trans jlo]
  have sq := Nat.pow_le_pow_left fc 2
  change j≤2^B*O^2 at ord
  have pay := Nat.mul_le_mul_left (16*(2^r)^2*j) ord
  have cf : (c+2)^2≤16*(2^r)^2*j*2^B := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos op : 0<O^2)
    nlinarith only [sq,pay]
  have rootBound : (j.sqrt+2)^2≤16*(2^r)^2*j*2^B := by
    have small := Nat.sqrt_le' j
    have s1 : 0<j.sqrt := Nat.sqrt_pos.mpr odd.pos
    have l : j.sqrt+2≤3*j.sqrt := by omega
    have rhs : j≤(2^r)^2*j*2^B := by
      exact (Nat.le_mul_of_pos_left _ (by positivity : 0<(2^r)^2)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    nlinarith only [Nat.pow_le_pow_left l 2,small,rhs]
  have cap : (max j.sqrt c+2)^2≤16*(2^r)^2*j*2^B := by
    rcases le_total j.sqrt c with le|le
    · simpa only [max_eq_right le] using cf
    · simpa only [max_eq_left le] using rootBound
  have eq : 2^(B+2*r+12)*j=4096*(2^r)^2*j*2^B := by
    rw [pow_add,pow_add,show 2*r=r*2 by ring,pow_mul];ring
  rw [eq,mul_pow]
  exact (Nat.mul_le_mul_left (14^2) cap).trans (by nlinarith)

theorem cost_square_from_order {j B r : ℕ} (odd : Odd j)
    (ord : j≤2^B*orderOf (2:ZMod j)^2) (tau : j.divisors.card≤2^r) :
    (14*(layerCost j+2))^2≤2^(B+2*r+12)*j :=
  height_square_from_order odd (whole_degree_factor_count odd) ord tau

#print axioms height_square_from_order
#print axioms cost_square_from_order
end
end CunninghamChain.JonesFactorCounting
