import Green39CyclicGapTail
import Green39TripleEntropy

/-! # High-probability interval covers with length slightly above k log k -/

open Real Filter Topology Finset Green39CyclicGaps Green39CyclicGapTail Green39TripleEntropy
open Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39CyclicTripleUpper

noncomputable def length (b : ℝ) (k : ℕ) : ℕ := ⌈b*k*log k⌉₊

private theorem loss {K N m z a b : ℝ} (kn : 1≤K) (np : 0<N-1)
    (zp : 0≤z) (ap : 0<a) (ab : a<b) (fit : N-1≤K^2+2*K)
    (big : (b+2*a)/(b-a)≤K) (low : b*K*z ≤ m) :
    a*z ≤ m*(K-1)/(N-1) := by
  have gap := (div_le_iff₀ (sub_pos.mpr ab)).mp big
  have c : a*(N-1) ≤ b*K*(K-1) := by
    nlinarith only [mul_le_mul_of_nonneg_left fit ap.le,mul_le_mul_of_nonneg_right gap (zero_le_one.trans kn)]
  apply (le_div_iff₀ np).mpr
  nlinarith only [mul_le_mul_of_nonneg_right c zp,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr kn)]

theorem upper_rate {a b : ℝ} (one : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k →
      chance (fun A => A+interval p (length b k) ≠ univ) k ≤ exp (-(a-1)*log k) := by
  have ap := zero_lt_one.trans one
  have bp := ap.trans ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (b:=1) (C:=4*b) zero_lt_one (by positivity) 1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((b+2*a)/(b-a)),top.eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2:ℕ)] with k dom big zz two
  intro p _ eq
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have sq : k^2≤p := eq ▸ Nat.sqrt_le' p
  have endpt : p<(k+1)^2 := eq ▸ Nat.lt_succ_sqrt' p
  have fit : (p:ℝ)-1 ≤ (k:ℝ)^2+2*k := by
    have p2 : (p:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast endpt.le
    linarith only [p2]
  have sz : 4*b*log k ≤ (k:ℝ) := by simpa only [pow_one,one_mul,exp_log kp] using dom
  let m := length b k
  have low : b*(k:ℝ)*log k ≤ m := Nat.le_ceil _
  have high : (m:ℝ)< b*(k:ℝ)*log k+1 := Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg bp.le kp.le) (zero_le_one.trans zz))
  have sqr : (k:ℝ)^2≤p := by exact_mod_cast sq
  have k2 : (2:ℝ)≤k := by exact_mod_cast two
  have mfit : m < p := by
    exact_mod_cast (show (m:ℝ)<p by nlinarith only [mul_le_mul_of_nonneg_right sz kp.le,high,sqr,mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) k2])
  have kl : k≤p := eq ▸ Nat.sqrt_le_self p
  have pp : 1<p := by omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  have tail := finite_gap_tail (n:=n) (k:=j) (m:=m) (by omega) (by omega) (by omega)
  have pen := loss (K:=((j+1:ℕ):ℝ)) (N:=((n+1:ℕ):ℝ)) (m:=m) (by linarith only [k2])
    (sub_pos.mpr (by exact_mod_cast pp)) (zero_le_one.trans zz) ap ab fit big low
  push_cast at pen
  simp only [add_sub_cancel_right] at pen
  apply tail.trans
  calc
    _ = exp (log ((j+1:ℕ):ℝ) - (m:ℝ)*j/n) := by
      rw [sub_eq_add_neg,exp_add,exp_log (by positivity)]
      push_cast
      rw [neg_mul,neg_div]
    _ ≤ _ := by apply exp_le_exp.mpr;push_cast;linarith only [pen]

#print axioms upper_rate

end Green39CyclicTripleUpper
