import Erdos478RisingMatchTriples

/-! # Orientation of matches for equal or disjoint prime supports -/
namespace Erdos478.RisingOverlaps.RationalWindow
open AnchorQuotients
variable {p ℓ v : ℕ} {a b : Anchor ℓ v p}

def Shared (a b : Anchor ℓ v p) := ∃ r : ℕ,r.Prime ∧ r∣a.q ∧ r∣b.q

theorem share_of_increase {i I j J : ℕ} (ha : i < I) (hb : j < J) (h : Agree a b i I j J) :
    Shared a b := by
  have bot := forward_denominators (by omega) (by omega) (increasing_agree ha hb h)
  have base : 1<a.q := by have := a.proper;have := a.fraction_pos;omega
  let r := a.q.minFac
  have prime : r.Prime := Nat.minFac_prime (by omega)
  have dvd : r∣a.q := Nat.minFac_dvd _
  exact ⟨r,prime,dvd,prime.dvd_of_dvd_pow (bot ▸ dvd_pow dvd (by omega : I-i≠0))⟩

theorem no_reverse_shared (shared : Shared a b) {i I j J : ℕ} (ha : i < I) (hb : J < j)
    (h : Agree a b i I j J) : False := by
  obtain ⟨r,prime,da,db⟩ := shared
  have eq : (a.ordered i I).rational=(b.ordered j J).rational :=
    (ordered_rational ..).trans (h.trans (ordered_rational ..).symm)
  rw [Anchor.ordered,dif_pos ha,Anchor.ordered,dif_neg hb.not_gt,dif_pos hb] at eq
  let A := a.coord i (I-i) (by omega)
  let B := b.coord J (j-J) (by omega)
  have cross : A.top*B.top=B.bottom*A.bottom := by
    exact_mod_cast (sub_eq_zero.mp (Label.rational_iff_det.mp eq) : (A.top:ℤ)*B.top=(B.bottom:ℤ)*A.bottom)
  have da' : r∣A.bottom := dvd_pow da (by omega : I-i≠0)
  have db' : r∣B.bottom := dvd_pow db (by omega : j-J≠0)
  have no {x y : ℕ} (cop : x.Coprime y) (dy : r∣y) : ¬r∣x :=
    fun dx => prime.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dx dy)
  have prod : r∣A.top*B.top := cross ▸ dvd_mul_of_dvd_right da' B.bottom
  exact (prime.dvd_mul.mp prod).elim (no A.coprime da') (no B.coprime db')

theorem no_reverse_tail {i I j J : ℕ} (pi : 0 < i) (pJ : 0 < J) (ha : i < I) (hb : J < j)
    (h : Agree a b i I j J) : False := by
  have large := tail_increasing (a:=a) pi ha
  have small : entry b J/entry b j<1 :=
    (div_lt_one (prefix_pos b j)).mpr ((one_lt_div (prefix_pos b J)).mp (tail_increasing pJ hb))
  exact (lt_asymm large (h ▸ small))

#print axioms share_of_increase
#print axioms no_reverse_shared
#print axioms no_reverse_tail
end Erdos478.RisingOverlaps.RationalWindow
