import Erdos478CommensurateRisingProducts

/-! # Exact rational prefix coordinates for every reduced factorial anchor -/
namespace Erdos478.RisingOverlaps
open AnchorQuotients

theorem rise_word (q x h : ℕ) (hq : 0<q) :
    rise ((x:ℚ)/q) h=(word q x h:ℚ)/(q:ℚ)^h := by
  induction h with
  | zero => simp [rise,word]
  | succ h ih =>
    simp only [rise,word,ih,Nat.cast_mul,Nat.cast_add,pow_succ]
    rw [mul_div_mul_comm]
    congr 1
    field_simp

namespace RationalWindow
variable {p ℓ v : ℕ}

def phase (a : Anchor ℓ v p) : ℚ := (a.t:ℚ)/a.q
def entry (a : Anchor ℓ v p) (i : ℕ) : ℚ := rise (phase a) i

theorem phase_pos (a : Anchor ℓ v p) : 0<phase a := by
  exact div_pos (by exact_mod_cast a.fraction_pos) (by exact_mod_cast a.fraction_pos.trans a.proper)

theorem prefix_pos (a : Anchor ℓ v p) (i : ℕ) : 0<entry a i := rise_pos (phase_pos a) i

theorem rational_forward (a : Anchor ℓ v p) (i h : ℕ) (hh : 0<h) :
    (Label.forward (a.coord i h hh)).rational=rise (phase a+i) h := by
  have hq := a.fraction_pos.trans a.proper
  have eq : phase a+i=((a.t+a.q*i:ℕ):ℚ)/a.q := by
    unfold phase
    push_cast
    field_simp
  rw [eq,rise_word _ _ _ hq]
  change ((word a.q (a.t+a.q*i) h:ℕ):ℚ)/((a.q^h:ℕ):ℚ)=_
  push_cast
  rfl

theorem forward_denominators {a b : Anchor ℓ v p} {i j h k : ℕ} (hh : 0<h) (hk : 0<k)
    (eq : rise (phase a+i) h=rise (phase b+j) k) : a.q^h=b.q^k := by
  let A := a.coord i h hh
  let B := b.coord j k hk
  have r : (Label.forward A).rational=(Label.forward B).rational :=
    (rational_forward ..).trans (eq.trans (rational_forward ..).symm)
  have det := Label.rational_iff_det.mp r
  have cross : A.top*B.bottom=B.top*A.bottom := by
    exact_mod_cast (sub_eq_zero.mp det : (A.top:ℤ)*B.bottom=(B.top:ℤ)*A.bottom)
  exact Nat.dvd_antisymm (A.coprime.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left _ _))
    (B.coprime.symm.dvd_of_dvd_mul_left (cross.symm ▸ dvd_mul_left _ _))

theorem prefix_increment (a : Anchor ℓ v p) (i h : ℕ) :
    entry a (i+h)/entry a i=rise (phase a+i) h := by
  rw [entry,rise_add]
  exact mul_div_cancel_left₀ _ (prefix_pos a i).ne'

theorem ordered_rational (a : Anchor ℓ v p) (i j : ℕ) :
    (a.ordered i j).rational=entry a j/entry a i := by
  rcases lt_trichotomy i j with f|rfl|g
  · rw [AnchorQuotients.Anchor.ordered,dif_pos f,rational_forward,←prefix_increment,Nat.add_sub_of_le f.le]
  · simp [AnchorQuotients.Anchor.ordered,Label.rational,Label.num,Label.den,(prefix_pos a i).ne']
  · rw [AnchorQuotients.Anchor.ordered,dif_neg g.not_gt,dif_pos g]
    have reciprocal (z : Forward ℓ v) : (Label.backward z).rational=((Label.forward z).rational)⁻¹ := by
      simp [Label.rational,Label.num,Label.den]
    rw [reciprocal,rational_forward,←prefix_increment,Nat.add_sub_of_le g.le,inv_div]

#print axioms rational_forward
#print axioms forward_denominators
#print axioms ordered_rational
end RationalWindow
end Erdos478.RisingOverlaps
