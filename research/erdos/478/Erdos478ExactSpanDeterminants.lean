import Erdos478QuotientSpanShells

/-! # Determinant height at the actual larger gap of the pair -/
namespace Erdos478.AnchorQuotients
open Finset Real
open scoped Classical
noncomputable section
variable {ℓ v : ℕ}

theorem Forward.span_height {Q H : ℕ} {a : Forward ℓ v} (fit : a.Fits Q H) :
    a.top≤(2*Q*H)^a.h ∧ a.bottom≤(2*Q*H)^a.h := by
  obtain ⟨q,x,h⟩ := fit
  have hp := a.gap_pos.trans_le h
  have bound : a.x+a.q*H≤2*Q*H := by nlinarith [Nat.mul_le_mul_right H q]
  have base : a.q≤2*Q*H := by nlinarith [Nat.mul_le_mul_left Q (show 1≤H by omega)]
  exact ⟨word_bound bound h,Nat.pow_le_pow_left base _⟩

theorem Label.span_height {Q H : ℕ} {a : Label ℓ v} (fit : a.Fits Q H) :
    a.num≤(2*Q*H)^a.span ∧ a.den≤(2*Q*H)^a.span := by
  cases a with
  | one => simp [Label.span,Label.num,Label.den]
  | forward a => exact Forward.span_height fit
  | backward a => exact (Forward.span_height fit).symm

theorem span_log_det {Q H : ℕ} (q : 0<Q) (h : 0<H) {z : Label ℓ v × Label ℓ v}
    (mem : z∈pairs ℓ v Q H) :
    log ((Label.det z.1 z.2).natAbs:ℝ)≤2*(radius z:ℝ)*log (2*(Q:ℝ)*H) := by
  obtain ⟨fa,fb,ne⟩ := mem_pairs.mp mem
  let T := (2*Q*H)^(radius z)
  have pos : 0<2*Q*H := by positivity
  have ha := Nat.pow_le_pow_right pos (le_max_left z.1.span z.2.span)
  have hb := Nat.pow_le_pow_right pos (le_max_right z.1.span z.2.span)
  obtain ⟨an,ad⟩ := Label.span_height fa
  obtain ⟨bn,bd⟩ := Label.span_height fb
  have A : z.1.num*z.2.den≤T*T := Nat.mul_le_mul (an.trans ha) (bd.trans hb)
  have B : z.2.num*z.1.den≤T*T := Nat.mul_le_mul (bn.trans hb) (ad.trans ha)
  have bound : (Label.det z.1 z.2).natAbs≤T*T := by
    rw [Label.det,←Nat.cast_mul,←Nat.cast_mul]
    rcases le_total (z.1.num*z.2.den) (z.2.num*z.1.den) with le|le
    · rw [Int.natAbs_natCast_sub_natCast_of_le le]
      exact (Nat.sub_le ..).trans B
    · rw [Int.natAbs_natCast_sub_natCast_of_ge le]
      exact (Nat.sub_le ..).trans A
  apply (log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr ne)) (Nat.cast_le.mpr bound)).trans_eq
  rw [←pow_two]
  push_cast [T]
  rw [log_pow,log_pow]
  ring

#print axioms span_log_det
end
end Erdos478.AnchorQuotients
