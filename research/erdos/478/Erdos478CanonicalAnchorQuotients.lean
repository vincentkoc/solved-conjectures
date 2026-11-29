import Erdos478OrientedQuotientDeterminants
import Mathlib.Data.Nat.Prime.Factorial

/-! # Factorial quotients on the original positive index interval at rational anchors -/
namespace Erdos478.AnchorQuotients

/-- The first factor after index `s` is `t/q` modulo the prime. -/
@[ext] structure Anchor (ℓ v p : ℕ) where
  q : ℕ
  t : ℕ
  s : ℕ
  fraction_pos : 0<t
  proper : t<q
  base_lt : q<p
  start_pos : 0<s
  start_lt : s<p
  reduced : t.Coprime q
  valuation : q.factorization ℓ=v
  pivot : (q:ZMod p)*((s:ZMod p)+1)=(t:ZMod p)

namespace Anchor
variable {ℓ v p : ℕ}

def coord (a : Anchor ℓ v p) (i h : ℕ) (hh : 0<h) : Forward ℓ v where
  q := a.q
  x := a.t+a.q*i
  h := h
  base_pos := a.fraction_pos.trans a.proper
  start_pos := a.fraction_pos.trans_le (Nat.le_add_right ..)
  gap_pos := hh
  reduced := (Nat.coprime_add_mul_left_left ..).mpr a.reduced
  valuation := a.valuation

theorem word_matches (a : Anchor ℓ v p) (i h : ℕ) :
    (word a.q (a.t+a.q*i) h:ZMod p)*(a.s+i).factorial =
      (a.q:ZMod p)^h*(a.s+i+h).factorial := by
  induction h with
  | zero => simp [word]
  | succ h ih =>
    have factor : (((a.t+a.q*i)+a.q*h:ℕ):ZMod p)=(a.q:ZMod p)*(a.s+i+h+1) := by
      push_cast
      rw [←a.pivot]
      ring
    rw [word,Nat.cast_mul,factor,pow_succ,Nat.add_succ,Nat.factorial_succ,Nat.cast_mul]
    push_cast
    linear_combination (a.q:ZMod p)*(a.s+i+h+1)*ih

theorem factorial_ne_zero [hp : Fact p.Prime] {i : ℕ} (hi : i<p) : (i.factorial:ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,hp.out.dvd_factorial]
  exact hi.not_ge

theorem base_ne_zero (a : Anchor ℓ v p) : (a.q:ZMod p)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact fun dv => a.base_lt.not_ge (Nat.le_of_dvd (a.fraction_pos.trans a.proper) dv)

theorem forward_value [Fact p.Prime] (a : Anchor ℓ v p) (i h : ℕ) (hh : 0<h) (valid : a.s+i+h<p) :
    Label.value p (.forward (a.coord i h hh)) =
      (((a.s+i+h).factorial:ℕ):ZMod p)/(a.s+i).factorial := by
  change ((word a.q (a.t+a.q*i) h:ℕ):ZMod p)/((a.q^h:ℕ):ZMod p)=_
  push_cast
  apply (div_eq_div_iff (pow_ne_zero _ a.base_ne_zero) (factorial_ne_zero (by omega : a.s+i<p))).mpr
  simpa only [mul_comm] using a.word_matches i h

theorem backward_value [Fact p.Prime] (a : Anchor ℓ v p) (i h : ℕ) (hh : 0<h) (valid : a.s+i+h<p) :
    Label.value p (.backward (a.coord i h hh)) =
      (((a.s+i).factorial:ℕ):ZMod p)/(a.s+i+h).factorial := by
  simpa only [Label.value,Label.num,Label.den,inv_div] using
    congrArg (Inv.inv : ZMod p → ZMod p) (a.forward_value i h hh valid)

theorem coord_injective [Fact p.Prime] {a b : Anchor ℓ v p} {i j h k : ℕ}
    (hh : 0<h) (hk : 0<k) (eq : a.coord i h hh=b.coord j k hk) : a=b ∧ i=j ∧ h=k := by
  have q : a.q=b.q := congrArg Forward.q eq
  have x : a.t+a.q*i=b.t+b.q*j := congrArg Forward.x eq
  have gap : h=k := congrArg Forward.h eq
  have t : a.t=b.t := by
    have m := congrArg (·%a.q) x
    simpa [←q,Nat.mod_eq_of_lt a.proper,Nat.mod_eq_of_lt (q ▸ b.proper : b.t<a.q)] using m
  have ijeq : i=j := by
    rw [←t,←q] at x
    exact Nat.eq_of_mul_eq_mul_left (a.fraction_pos.trans a.proper) (Nat.add_left_cancel x)
  have ss : (a.s:ZMod p)=(b.s:ZMod p) := by
    have d : (a.q:ZMod p)*((a.s:ZMod p)+1)=(a.q:ZMod p)*((b.s:ZMod p)+1) := by
      rw [a.pivot,q,b.pivot,t]
    exact add_right_cancel (mul_left_cancel₀ a.base_ne_zero d)
  have sn : a.s=b.s := by
    simpa only [ZMod.val_natCast_of_lt a.start_lt,ZMod.val_natCast_of_lt b.start_lt] using congrArg ZMod.val ss
  exact ⟨Anchor.ext q t sn,ijeq,gap⟩

#print axioms coord_injective
#print axioms word_matches
#print axioms forward_value
#print axioms backward_value
end Anchor
end Erdos478.AnchorQuotients
