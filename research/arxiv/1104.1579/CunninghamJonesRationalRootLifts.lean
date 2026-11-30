import CunninghamJonesLinearFactors

/-! A root in a fixed degree gives one compatible dyadic residue across parameters. -/
namespace CunninghamChain.JonesRootLifts
open Polynomial

def hasRoot (t j : ℕ) : Prop :=
  ∃ x : ℚ, ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)).IsRoot x

structure RootData (t j y : ℕ) : Prop where
  positive : 0 < y
  small : 2*y < 2^t
  growth : (2*y-1)^j < 2^t
  fixedPoint : y + 3 * 2^j * y^(j+1) = 1 + 2^t*(2*y+1)

theorem root_data {t j : ℕ} (ht : 3 ≤ t) (odd : Odd t) (hj : 0 < j) (hit : hasRoot t j) :
    ∃ y, RootData t j y := by
  obtain ⟨x,hx⟩ := hit
  obtain ⟨b,_,pos,⟨y,hy⟩,_,bound,eq,cons⟩ := jones_rational_root_data _ t j ht odd rfl hj x hx
  rw [hy] at pos bound eq
  have eight : 8 ≤ 2^t := (Nat.pow_le_pow_right (by decide) ht : 2^3 ≤ 2^t)
  have small : jonesConstant t < 2^t := by omega
  have grow := jones_root_power_bound hj pos eq
  refine ⟨y,⟨by omega,bound.trans_lt small,grow.trans_lt small,?_⟩⟩
  rw [mul_pow,pow_succ 2 j] at eq
  nlinarith only [eq,cons,congrArg (fun z : ℕ => z*(2*y+1)) cons]

theorem fixed_mod {t j y d : ℕ} (r : RootData t j y) (hd : d≤t) :
    y+3*2^j*y^(j+1) ≡ 1 [MOD 2^d] := by
  rw [r.fixedPoint]
  exact (Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 hd) _))

theorem same_residue {s t j y z : ℕ} (a : RootData s j y) (b : RootData t j z)
    (hj : 0<j) (st : s≤t) : y≡z [MOD 2^s] := by
  have lift (d : ℕ) (ds : d ≤ s) : y≡z [MOD 2^d] := by
    induction d with
    | zero => simp only [pow_zero,Nat.ModEq,Nat.mod_one]
    | succ d ih =>
      have old := (ih (by omega)).pow (j+1)
      have ht := ((old.mul_left' 2).mul_left (3*2^(j-1)))
      have fac : 3*2^(j-1)*2=3*2^j := by
        rw [mul_assoc,←pow_succ, Nat.sub_add_cancel hj]
      rw [←mul_assoc,←mul_assoc,fac,mul_comm 2 (2^d),←pow_succ] at ht
      exact ht.add_right_cancel ((fixed_mod a ds).trans (fixed_mod b (ds.trans st)).symm)
  exact lift s le_rfl

theorem parameter_separation {s t j : ℕ} (hs : 3 ≤ s) (so : Odd s) (to' : Odd t)
    (st : s<t) (hj : 0<j) (as' : hasRoot s j) (at' : hasRoot t j) : j*(s+1)<t := by
  obtain ⟨y,a⟩ := root_data hs so hj as'
  obtain ⟨z,b⟩ := root_data (by omega) to' hj at'
  have ne : y≠z := by
    rintro rfl
    have e := a.fixedPoint.symm.trans b.fixedPoint
    have lt : (2:ℕ)^s<2^t := (Nat.pow_lt_pow_iff_right (by decide)).mpr st
    have p : 0<2*y+1 := by omega
    have := Nat.mul_lt_mul_of_pos_right lt p
    omega
  have modEq := same_residue a b hj st.le
  have low : y<2^s := by have := a.small;omega
  have ordered : y<z := by
    by_contra! h
    exact ne (modEq.eq_of_lt_of_lt low (h.trans_lt low))
  have lower := Nat.le_of_dvd (Nat.sub_pos_of_lt ordered) ((Nat.modEq_iff_dvd' ordered.le).mp modEq)
  have size : 2^(s+1)≤2*z-1 := by rw [pow_succ];have := a.positive;omega
  have grow := (Nat.pow_le_pow_left size j).trans_lt b.growth
  rw [←pow_mul,Nat.mul_comm (s+1) j] at grow
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp grow

#print axioms root_data
#print axioms same_residue
#print axioms parameter_separation
end CunninghamChain.JonesRootLifts
