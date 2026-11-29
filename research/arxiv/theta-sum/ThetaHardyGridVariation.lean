import ThetaRationalRowApproximation

/-! A bounded-variation quadrature error independent of the common-grid denominator. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyGridVariation

def below (p q t : ℕ) := ((range p).filter fun k => q*k/p<t).card

lemma prefix_range {p q t : ℕ} (hp : 0<p) (hq : 0<q) (ht : t ≤ q) :
    (range p).filter (fun k => q*k/p<t)=range ⌈(t : ℝ)*p/q⌉₊ := by
  let e := ⌈(t : ℝ)*p/q⌉₊
  have hqr : (0 : ℝ)<q := Nat.cast_pos.mpr hq
  have he (k : ℕ) : e ≤ k ↔ t ≤ q*k/p := by
    dsimp [e]
    rw [Nat.ceil_le,div_le_iff₀ hqr,Nat.le_div_iff_mul_le hp]
    norm_cast
    rw [Nat.mul_comm k q]
  have hep : e ≤ p := (he p).mpr ((Nat.le_div_iff_mul_le hp).mpr (Nat.mul_le_mul_right p ht))
  have hf : (range p).filter (fun k => q*k/p<t)=range e := by
    ext k
    have hh : q*k/p<t ↔ k<e := by simpa only [not_le] using (not_congr (he k)).symm
    simp only [mem_filter,mem_range,hh]
    omega
  exact hf

lemma prefix_count {p q t : ℕ} (hp : 0<p) (hq : 0<q) (ht : t ≤ q) :
    below p q t = ⌈(t : ℝ)*p/q⌉₊ := by simp [below,prefix_range hp hq ht]

private lemma telescope (f : ℕ → ℝ) {q z : ℕ} (hz : z ≤ q) :
    f z=f q-∑ t ∈ range q, (if z<t+1 then f (t+1)-f t else 0) := by
  induction q with
  | zero =>
    obtain rfl : z=0 := by omega
    simp
  | succ n ih =>
    by_cases he : z ≤ n
    · rw [sum_range_succ,if_pos (show z<n+1 by omega)]
      linarith only [ih he]
    · obtain rfl : z=n+1 := by omega
      have hh : ∀ t ∈ range (n+1), ¬n+1<t+1 := fun t ht => by have := mem_range.mp ht;omega
      rw [sum_eq_zero (fun t ht => if_neg (hh t ht)),sub_zero]

private theorem parts {p q : ℕ} (hp : 0<p) (hq : 0<q) (f : ℕ → ℝ) :
    ∑ k ∈ range p, f (q*k/p)=(p : ℝ)*f q-
      ∑ t ∈ range q, (below p q (t+1) : ℝ)*(f (t+1)-f t) := by
  have he (k : ℕ) (hk : k ∈ range p) := telescope f (q:=q)
    (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hq)))
  rw [sum_congr rfl he,sum_sub_distrib,sum_comm (s:=range p) (t:=range q)]
  simp only [sum_const,card_range,nsmul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp [below,mul_sub]

theorem error {p q : ℕ} (hp : 0<p) (hq : 0<q) (f : ℕ → ℝ) :
    |(∑ k ∈ range p, f (q*k/p))-(p : ℝ)/q*(∑ t ∈ range q, f t)| ≤
      ∑ t ∈ range q, |f (t+1)-f t| := by
  have hqr : (0 : ℝ)<q := Nat.cast_pos.mpr hq
  have hu := parts hq hq f
  simp only [Nat.mul_div_cancel_left _ hq] at hu
  have hc {t : ℕ} (ht : t ∈ range q) : below q q (t+1)=t+1 := by
    rw [prefix_count hq hq (mem_range.mp ht),mul_div_cancel_right₀ _ hqr.ne']
    exact Nat.ceil_natCast (R:=ℝ) (t+1)
  have he : (∑ k ∈ range p, f (q*k/p))-(p : ℝ)/q*(∑ t ∈ range q, f t) =
      ∑ t ∈ range q, (((p : ℝ)/q*(t+1 : ℕ)-(below p q (t+1) : ℝ))*(f (t+1)-f t)) := by
    rw [parts hp hq,hu,mul_sub,mul_sum,← mul_assoc ((p : ℝ)/q) q (f q),div_mul_cancel₀ _ hqr.ne',sub_sub_sub_cancel_left,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    rw [hc ht]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t ht
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right _ (abs_nonneg _)).trans (one_mul _).le
  rw [prefix_count hp hq (mem_range.mp ht)]
  let y := ((t+1 : ℕ) : ℝ)*p/q
  have hy : 0 ≤ y := by dsimp [y];positivity
  have hlo := Nat.le_ceil y
  have hhi := Nat.ceil_lt_add_one hy
  rw [show (p : ℝ)/q*(t+1 : ℕ)=y by unfold y;ring]
  exact abs_le.mpr ⟨by linarith only [hhi],by linarith only [hlo]⟩

private lemma alternating_range (n : ℕ) : ∑ k ∈ range n, (-1 : ℝ)^k = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    split_ifs <;> first | omega | norm_num

theorem alternating {p q : ℕ} (hp : 0<p) (hq : 0<q) (f : ℕ → ℝ) :
    |∑ k ∈ range p, ((-1 : ℝ)^k*f (q*k/p))| ≤ |f q|+∑ t ∈ range q, |f (t+1)-f t| := by
  let v (k : ℕ) := (-1 : ℝ)^k
  have hb (N : ℕ) : |∑ k ∈ range N, v k| ≤ 1 := by
    unfold v
    rw [alternating_range]
    split_ifs <;> norm_num
  have he (k : ℕ) (hk : k ∈ range p) : v k*f (q*k/p) = v k*f q-
      ∑ t ∈ range q, if q*k/p<t+1 then v k*(f (t+1)-f t) else 0 := by
    rw [telescope f (q:=q) (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hq))),mul_sub,mul_sum]
    simp only [mul_ite,mul_zero]
  change |∑ k ∈ range p, v k*f (q*k/p)| ≤ _
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,sum_comm (s:=range p) (t:=range q)]
  apply (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hb p) (abs_nonneg (f q))
  · apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro t ht
    rw [← sum_filter,prefix_range hp hq (mem_range.mp ht),← sum_mul,abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hb _) (abs_nonneg (f (t+1)-f t))

#print axioms alternating
#print axioms prefix_count
#print axioms error
end Arxiv.«2501.03234».ThetaHardyGridVariation
