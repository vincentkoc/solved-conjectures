import Erdos478MixedDenominatorMatchBounds

/-! # Rational keys for factorial matches across arbitrary denominator classes -/
namespace Erdos478.WeightedOverlaps
open AnchorQuotients RisingOverlaps RisingOverlaps.RationalWindow
variable {p ℓ v : ℕ}

theorem prefix_ne_forward (a : Anchor ℓ v p) {i j : ℕ} (lt : i<j) : entry a i≠entry a j := by
  intro eq
  let h := j-i
  have pos : 0<h := Nat.sub_pos_of_lt lt
  let A := a.coord i h pos
  have rat : (Label.forward A).rational=1 := by
    rw [rational_forward,←prefix_increment,show i+h=j from Nat.add_sub_of_le lt.le,←eq,div_self (prefix_pos a i).ne']
  change (A.top:ℚ)/A.bottom=1 at rat
  have nz : (A.bottom:ℚ)≠0 := by exact_mod_cast (Nat.pow_pos A.base_pos : 0<A.bottom).ne'
  have top : A.top=A.bottom := by exact_mod_cast (by simpa only [one_mul] using (div_eq_iff nz).mp rat : (A.top:ℚ)=A.bottom)
  have gcd := A.coprime.gcd_eq_one
  rw [top,Nat.gcd_self] at gcd
  have den : 1<A.bottom := one_lt_pow₀ (show 1<a.q from by have := a.fraction_pos;have := a.proper;omega) pos.ne'
  omega

theorem prefix_injective (a : Anchor ℓ v p) : Function.Injective (entry a) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (prefix_ne_forward a lt eq).elim
  · exact same
  · exact (prefix_ne_forward a gt eq.symm).elim

def matchKey (a b : Anchor ℓ v p) (i j : ℕ) := entry a i/entry b j

theorem key_iff (a b : Anchor ℓ v p) (i I j J : ℕ) :
    matchKey a b i j=matchKey a b I J ↔ Agree a b i I j J := by
  rw [matchKey,matchKey,Agree,div_eq_div_iff (prefix_pos b j).ne' (prefix_pos b J).ne',
    div_eq_div_iff (prefix_pos a i).ne' (prefix_pos b j).ne']
  constructor <;> intro h <;> linarith only [h]

theorem left_of_equal_right (a b : Anchor ℓ v p) {i I j : ℕ} (h : matchKey a b i j=matchKey a b I j) : i=I :=
  prefix_injective a ((div_left_inj' (prefix_pos b j).ne').mp h)

#print axioms prefix_injective
#print axioms key_iff
end Erdos478.WeightedOverlaps
