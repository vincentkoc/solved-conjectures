import CunninghamConjugateCover
import CunninghamAffineParameterMask

/-! The surviving positive exponents give an admissible affine family in odd centers. -/
namespace CunninghamChain.PrimeReturns.ConjugateCover
open Finset

def step : ℕ := 2*modulus
def slope (j : ℕ) : ℕ := 2^j*step
def intercept (first : Bool) (j : ℕ) : ℕ := orbitValue first (representative first) j
def center (first : Bool) (n : ℕ) : ℕ := step*n+representative first

theorem center_properties (first : Bool) (n : ℕ) :
    Odd (center first n) ∧ center first n ≡ representative first [MOD modulus] := by
  constructor
  · obtain ⟨r,hr⟩ : Odd (representative first) := by cases first <;> decide
    exact ⟨modulus*n+r,by unfold center step;rw [hr];ring⟩
  · unfold center step
    rw [show 2*modulus*n=modulus*(2*n) by ring]
    simp [Nat.ModEq]

theorem affine_value (first : Bool) (n j : ℕ) :
    slope j*n+intercept first j=orbitValue first (center first n) j :=
  (affine_orbit first (by cases first <;> decide : 0<representative first) step n j).symm

theorem selected_admissible (first : Bool) (J : Finset ℕ)
    (allowed : ∀ j∈J, 0<j ∧ j%36∈freeSites)
    (p : ℕ) (pp : p.Prime) : ∃ n : ℕ, ∀ j∈J, ¬p∣slope j*n+intercept first j := by
  have bp : 0<representative first := by cases first <;> decide
  by_cases div : p∣step
  · refine ⟨0, fun j hj h => ?_⟩
    have cop := ((cover_classes first bp (Nat.ModEq.refl _) j).2).mpr (allowed j hj).2
    rw [mul_zero,zero_add] at h
    rcases pp.dvd_mul.mp div with two|inMod
    · have eq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two
      subst p
      have even : 2∣2^j*representative first := dvd_mul_of_dvd_left
        (dvd_pow_self 2 (allowed j hj).1.ne') _
      have pos : 0<2^j*representative first := Nat.mul_pos (by positivity) bp
      cases first <;> simp [intercept,orbitValue] at h <;> omega
    · exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt h inMod cop
  · let : Fact p.Prime := ⟨pp⟩
    have unit := (ZMod.natCast_eq_zero_iff step p).not.mpr div
    obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (-(representative first:ZMod p)/(step:ZMod p))
    have hz : ((center first n:ℕ):ZMod p)=0 := by unfold center;push_cast;rw [hn];field_simp;ring
    refine ⟨n,fun j _ bad => ?_⟩
    rw [affine_value] at bad
    have h := (ZMod.natCast_eq_zero_iff ..).mpr bad
    have cp : 0<center first n := Nat.add_pos_right _ bp
    have pos : 1≤2^j*center first n := Nat.mul_pos (by positivity) cp
    cases first <;> simp only [orbitValue,Bool.false_eq_true,if_false,if_true,Nat.cast_add,
      Nat.cast_sub pos,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h <;> simp [hz] at h

theorem form_bounds (first : Bool) (j : ℕ) :
    0<slope j ∧ slope j≤2^(j+28) ∧ intercept first j≤2^(j+28) := by
  have sp : 0<step := by decide
  have sl : step≤2^28 := by decide
  have lim : representative first+1≤2^28 := by cases first <;> decide
  rw [pow_add]
  refine ⟨Nat.mul_pos (by positivity) sp,Nat.mul_le_mul_left _ sl,?_⟩
  have adj := Nat.mul_le_mul_left (2^j) lim
  rw [Nat.mul_add,mul_one] at adj
  have pos := Nat.one_le_two_pow (n:=j)
  cases first <;> simp only [intercept,orbitValue,Bool.false_eq_true,if_false,if_true] <;> omega

#print axioms center_properties
#print axioms affine_value
#print axioms selected_admissible
#print axioms form_bounds
end CunninghamChain.PrimeReturns.ConjugateCover
