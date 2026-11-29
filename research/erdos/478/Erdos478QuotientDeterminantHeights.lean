import Erdos478OrientedQuotientDeterminants
import Mathlib.Data.Int.NatAbs

/-! # Uniform height bounds for the quotient determinants -/
namespace Erdos478.AnchorQuotients
variable {ℓ v : ℕ}

def scale (Q H : ℕ) := (2*Q*H)^H

def Forward.Fits (a : Forward ℓ v) (Q H : ℕ) : Prop := a.q≤Q ∧ a.x≤Q*H ∧ a.h≤H

def Label.Fits (a : Label ℓ v) (Q H : ℕ) : Prop :=
  match a with
  | .one => True
  | .forward z | .backward z => z.Fits Q H

theorem word_bound {q x T H : ℕ} (cost : x+q*H≤T) {h : ℕ} (hh : h≤H) :
    word q x h≤T^h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    have le : h≤H := by omega
    exact Nat.mul_le_mul (ih le) ((Nat.add_le_add_left (Nat.mul_le_mul_left q le) x).trans cost)

theorem Forward.height {a : Forward ℓ v} {Q H : ℕ} (fit : a.Fits Q H) :
    a.top≤scale Q H ∧ a.bottom≤scale Q H := by
  obtain ⟨q,x,h⟩ := fit
  have qp := a.base_pos.trans_le q
  have hp := a.gap_pos.trans_le h
  have nz : 0<2*Q*H := by positivity
  have base : a.q≤2*Q*H := by nlinarith [Nat.mul_le_mul_left Q (show 1≤H by omega)]
  have bound : a.x+a.q*H≤2*Q*H := by nlinarith [Nat.mul_le_mul_right H q]
  have powers := Nat.pow_le_pow_right nz h
  exact ⟨(word_bound bound h).trans powers,(Nat.pow_le_pow_left base _).trans powers⟩

theorem Label.height {a : Label ℓ v} {Q H : ℕ} (q : 0<Q) (h : 0<H) (fit : a.Fits Q H) :
    a.num≤scale Q H ∧ a.den≤scale Q H := by
  cases a with
  | one =>
    have pos : 0<scale Q H := by unfold scale; positivity
    exact ⟨pos,pos⟩
  | forward a => exact Forward.height fit
  | backward a => exact (Forward.height fit).symm

theorem Label.det_bound {a b : Label ℓ v} {Q H : ℕ} (q : 0<Q) (h : 0<H)
    (ha : a.Fits Q H) (hb : b.Fits Q H) : (a.det b).natAbs≤(scale Q H)^2 := by
  obtain ⟨an,ad⟩ := a.height q h ha
  obtain ⟨bn,bd⟩ := b.height q h hb
  have amax := Nat.mul_le_mul an bd
  have bmax := Nat.mul_le_mul bn ad
  rw [Label.det,←Nat.cast_mul,←Nat.cast_mul,pow_two]
  obtain le | le := le_total (a.num*b.den) (b.num*a.den)
  · rw [Int.natAbs_natCast_sub_natCast_of_le le]
    exact (Nat.sub_le ..).trans bmax
  · rw [Int.natAbs_natCast_sub_natCast_of_ge le]
    exact (Nat.sub_le ..).trans amax

theorem Label.exact_of_large {p Q H : ℕ} [Fact p.Prime] (hp : ℓ.Prime) (hv : 0<v)
    (q : 0<Q) (h : 0<H) (large : (scale Q H)^2<p) :
    Set.InjOn (Label.value (ℓ:=ℓ) (v:=v) p) {a | a.Fits Q H} := by
  intro a ha b hb eq
  by_contra ne
  have nz (c : Label ℓ v) (hc : c.Fits Q H) : (c.den:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro div
    have lower := Nat.le_of_dvd c.den_pos div
    have upper := (c.height q h hc).2
    have spos : 0<scale Q H := by unfold scale;positivity
    nlinarith
  have div := Label.prime_dvd_det (nz a ha) (nz b hb) eq
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (Label.det_ne hp hv ne)) div
  exact large.not_ge (lower.trans (Label.det_bound q h ha hb))

#print axioms Label.det_bound
#print axioms Label.exact_of_large
end Erdos478.AnchorQuotients
