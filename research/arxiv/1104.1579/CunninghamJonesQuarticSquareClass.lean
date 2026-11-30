import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! The quartic discriminant is never a rational square, uniformly in the integral shift. -/
namespace CunninghamChain.QuarticGalois

def discriminant (m : ℤ) : ℤ := 256*m^3-203*m^2+88*m-16

private theorem square_residue : ∀ m s : ZMod 64, 256*m^3-203*m^2+88*m-16≠s^2 := by
  decide +kernel

theorem discriminant_nonsquare (m : ℤ) : ¬IsSquare (discriminant m : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨s,hs⟩
  apply square_residue (m:ZMod 64) (s:ZMod 64)
  simpa only [discriminant,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_two]
    using congrArg (fun z : ℤ => (z:ZMod 64)) hs

theorem resolvent_integer_root {m y : ℤ} (root : y^3-y^2+(1-4*m)*y+3*m-1=0) :
    (m=0 ∧ y=1) ∨ (m=1 ∧ y=2) ∨ (m=12 ∧ y=7) := by
  have factor : (4*y-3)*(16*y^2-4*y+13-64*m)=25 := by linear_combination 64*root
  have dv : 4*y-3 ∣ (25:ℤ) := ⟨_,factor.symm⟩
  have cap := Int.le_of_dvd (by decide : (0:ℤ)<25) dv
  have neg := Int.le_of_dvd (by decide : (0:ℤ)<25) ((neg_dvd).mpr dv)
  have lo : -5≤y := by omega
  have hi : y≤7 := by omega
  interval_cases y <;> norm_num at root ⊢ <;> omega

#print axioms discriminant_nonsquare
#print axioms resolvent_integer_root
end CunninghamChain.QuarticGalois
