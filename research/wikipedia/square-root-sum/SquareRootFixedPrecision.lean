import SquareRootGeneratorGap

/-! A finite-precision integer comparator for the two-sided square-root sum. The same
inequality used in the published fixed-precision machine handles equality. -/
namespace PolyTime.RadicalSeparation

def lower (s : ℕ) (l : List ℕ) := (l.map fun n => Nat.sqrt (s^2*n)).sum

theorem lower_encloses (s : ℕ) (l : List ℕ) :
    (lower s l : ℝ) ≤ s*rootSum l ∧ s*rootSum l ≤ lower s l + (l.length : ℝ) := by
  induction l with
  | nil => simp [lower,rootSum]
  | cons n l ih =>
    let k := Nat.sqrt (s^2*n)
    have lo : (k:ℝ)^2 ≤ (s:ℝ)^2*n := by exact_mod_cast Nat.sqrt_le' (s^2*n)
    have hi : (s:ℝ)^2*n < ((k:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' (s^2*n)
    have eq : ((s:ℝ)*Real.sqrt n)^2 = (s:ℝ)^2*n := by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have h0 : 0 ≤ (s:ℝ)*Real.sqrt n := by positivity
    have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
    have h₁ : (k:ℝ) ≤ s*Real.sqrt n := by nlinarith
    have h₂ : (s:ℝ)*Real.sqrt n ≤ k+1 := by nlinarith
    change ((k + lower s l : ℕ) : ℝ) ≤ s*(Real.sqrt n+rootSum l) ∧
      (s:ℝ)*(Real.sqrt n+rootSum l) ≤ ((k+lower s l : ℕ):ℝ) + (l.length+1 : ℕ)
    push_cast
    constructor <;> linarith [ih.1,ih.2]

theorem Bounded.gap_units {ds : List ℕ} {x H : ℝ} (h : Bounded ds x H) (hH : 1 ≤ H)
    (hx : x ≠ 0) : 1 ≤ |x| * H^(2^ds.length-1) := by
  have gap := h.separation hH hx
  have hpow : 2 ^ ds.length = (2 ^ ds.length-1)+1 := by
    have := Nat.two_pow_pos ds.length
    omega
  rw [hpow,pow_succ,←mul_assoc] at gap
  exact (le_of_mul_le_mul_right (a:=H) (by simpa using gap) (by linarith : 0<H))

theorem compare_of_gap {a b : List ℕ} {t s : ℕ}
    (gaps : rootSum b < rootSum a → 1 ≤ (rootSum a - rootSum b) * t)
    (hs : (a.length+b.length+1)*t ≤ s) :
    decide (lower s a ≤ lower s b + b.length) = squareRootSumTwoSided a b := by
  have ha := lower_encloses s a
  have hb := lower_encloses s b
  change decide _ = decide (rootSum a ≤ rootSum b)
  apply decide_eq_decide.mpr
  constructor
  · intro test
    by_contra! lt
    have g := gaps lt
    have count : 0 ≤ (a.length:ℝ)+b.length+1 := by positivity
    have m := mul_le_mul_of_nonneg_left g count
    have scale : ((a.length:ℝ)+b.length+1)*(t:ℝ) ≤ s := by exact_mod_cast hs
    have bound := mul_le_mul_of_nonneg_right scale (sub_pos.mpr lt).le
    have htest : (lower s a:ℝ) ≤ (lower s b:ℝ) + b.length := by exact_mod_cast test
    nlinarith [ha.2,hb.1]
  · intro le
    have t := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg s : 0≤(s:ℝ))
    exact_mod_cast ha.1.trans (t.trans hb.2)

theorem compare_at_scale {ds a b : List ℕ} (cov : ∀ n ∈ a ++ b, Covered ds n)
    {H : ℕ} (hH : 0 < H) (hm : rootSum a + rootSum b ≤ H) {s : ℕ}
    (hs : (a.length+b.length+1)*H^(2^ds.length-1) ≤ s) :
    decide (lower s a ≤ lower s b + b.length) = squareRootSumTwoSided a b := by
  apply compare_of_gap _ hs
  intro lt
  have x := covered_sum (fun n hn => cov n (List.mem_append_left b hn))
  have y := covered_sum (fun n hn => cov n (List.mem_append_right a hn))
  have h := ((x.add y.neg).mono hm).gap_units (by exact_mod_cast hH : (1:ℝ) ≤ H)
    (sub_ne_zero.mpr lt.ne')
  rw [show rootSum a + -rootSum b = rootSum a - rootSum b from rfl, abs_of_pos (sub_pos.mpr lt)] at h
  simpa only [Nat.cast_pow] using h

theorem unrestricted_cover (l : List ℕ) : ∀ n ∈ l, Covered l n := by
  intro n hn
  exact ⟨1,[n],by simpa using hn,by simp⟩

#print axioms PolyTime.RadicalSeparation.lower_encloses
#print axioms PolyTime.RadicalSeparation.Bounded.gap_units
#print axioms PolyTime.RadicalSeparation.compare_of_gap
#print axioms PolyTime.RadicalSeparation.compare_at_scale
#print axioms PolyTime.RadicalSeparation.unrestricted_cover
end PolyTime.RadicalSeparation
