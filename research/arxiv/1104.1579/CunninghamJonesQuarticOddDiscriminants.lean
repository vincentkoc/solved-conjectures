import CunninghamJonesQuarticSquareClass
import CunninghamJonesExponentialFamily

/-! After division by four every Jones quartic resolvent discriminant is five modulo eight. -/
namespace CunninghamChain.JonesQuarticBanks
open Finset QuarticGalois JonesMonodromy
open scoped Classical
noncomputable section

def constant (u k : ℕ) := jonesConstant (2*u+1+2*k)
def half (u k : ℕ) := (constant u k:ℤ)/2
def disc (u k : ℕ) := discriminant (constant u k:ℤ)
def unitPart (u k : ℕ) := let d := half u k; 512*d^3-203*d^2+44*d-4

theorem constant_relation (u k : ℕ) : 3*(constant u k:ℤ)=2*((2:ℤ)^(2*u+1+2*k)+1) := by
  have odd : Odd (2*u+1+2*k) := ⟨u+k,by omega⟩
  exact_mod_cast odd_constant_identity odd

theorem half_shape (u k : ℕ) : (constant u k:ℤ)=2*half u k ∧ Odd (half u k) := by
  have h := constant_relation u k
  rw [show 2*u+1+2*k=(2*u+2*k)+1 by omega,pow_succ] at h
  unfold half
  constructor
  · omega
  · exact ⟨(constant u k:ℤ)/4,by omega⟩

theorem unit_value (u k : ℕ) : disc u k=4*unitPart u k := by
  unfold disc unitPart discriminant
  rw [(half_shape u k).1]
  ring

theorem unit_residue (u k : ℕ) : (unitPart u k:ZMod 8)=5 := by
  obtain ⟨v,eq⟩ := (half_shape u k).2
  have test : ∀ x : ZMod 8, 512*(2*x+1)^3-203*(2*x+1)^2+44*(2*x+1)-4=5 := by decide +kernel
  simpa [unitPart,eq] using test (v:ZMod 8)

theorem odd_bank_nonsquare (u : ℕ) {S : Finset ℕ} (odd : Odd S.card) :
    ¬IsSquare (∏ k∈S,disc u k) := by
  rintro ⟨z,hz⟩
  have scaled : (4:ℤ)^S.card*(∏ k∈S,unitPart u k)=z*z := by
    simpa only [unit_value,prod_mul_distrib,prod_const] using hz
  have cast : (4:ℚ)^S.card*(∏ k∈S,(unitPart u k:ℚ))=(z:ℚ)*z := by exact_mod_cast scaled
  have square : IsSquare ((∏ k∈S,unitPart u k:ℤ):ℚ) := by
    refine ⟨(z:ℚ)/2^S.card,?_⟩
    rw [Int.cast_prod]
    field_simp
    have e : (2:ℚ)^S.card*(2:ℚ)^S.card=4^S.card := by rw [←mul_pow];norm_num
    rw [←e] at cast
    linear_combination cast
  obtain ⟨v,eq⟩ := Rat.isSquare_intCast_iff.mp square
  have residue := congrArg (Int.castRingHom (ZMod 8)) eq
  have flip : (5:ZMod 8)^S.card=5 := by
    obtain ⟨n,hn⟩ := odd
    rw [hn,pow_succ,pow_mul,show (5:ZMod 8)^2=1 by decide,one_pow,one_mul]
  have no : ∀ y : ZMod 8, (5:ZMod 8)≠y*y := by decide +kernel
  apply no (v:ZMod 8)
  simpa only [map_prod,map_mul,Int.coe_castRingHom,unit_residue,prod_const,flip] using residue

#print axioms odd_bank_nonsquare
end
end CunninghamChain.JonesQuarticBanks
