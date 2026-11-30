import Mathlib.NumberTheory.Chebyshev

/-! Chebyshev's elementary lower estimate turns dyadic counts into relative prime density. -/
namespace CunninghamChain.JonesFactorCounting
open Filter Real
open scoped Topology

theorem four_grid_prime_lower {n : ℕ} (hn : 3≤n) : 4^n≤4*n*(4^n).primeCounting := by
  let Q : ℕ := 4^n
  have Qp : 0<Q := pow_pos (by decide) _
  have Qbig : 1<Q := Nat.one_lt_pow (by omega : n≠0) (by decide)
  have hlog : log (Q:ℝ) = 2*(n:ℝ)*log 2 := by
    have f : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
    simp [Q,log_pow,f];ring
  have next : log ((Q:ℝ)+1) ≤ (2*(n:ℝ)+1)*log 2 := by
    have s : Q+1≤Q*2 := by omega
    have h := Real.log_le_log (by positivity : 0<(Q:ℝ)+1) (by exact_mod_cast s : (Q:ℝ)+1≤Q*2)
    rw [Real.log_mul (by positivity) (by norm_num),hlog] at h
    linarith
  have power : (n+1)^2≤Q := by
    calc (n+1)^2 ≤ (2^n)^2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)) _
         _ = Q := by dsimp [Q];rw [←Nat.pow_right_comm]
  have half : 2*(2*n+1) ≤ Q := by nlinarith only [power,hn,Nat.zero_le ((n-3)^2),Nat.sub_add_cancel hn]
  have halfR : 2*(2*(n:ℝ)+1)*log 2 ≤ Q*log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast half) (log_nonneg (by norm_num))
  have lower := Chebyshev.pi_ge Q
  rw [div_le_iff₀ (log_pos (by exact_mod_cast Qbig)),hlog] at lower
  have goal : (Q:ℝ)≤4*(n:ℝ)*(Q.primeCounting:ℝ) := by
    apply le_of_mul_le_mul_right (a:=log 2) _ (log_pos (by norm_num))
    nlinarith only [lower,next,halfR]
  exact_mod_cast goal

theorem prime_grid_interpolate {B : ℕ→ℕ} (mono : Monotone B)
    (bound : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, n*K*B (4^n) ≤ 2*4^n) (b : ℕ) :
    ∀ᶠ X : ℕ in atTop, b*B X≤X.primeCounting := by
  obtain ⟨m,all⟩ := eventually_atTop.mp (bound (32*b+1))
  filter_upwards [eventually_ge_atTop (4^(m+3)),eventually_ge_atTop (1:ℕ)] with X large xp
  let n := Nat.log 4 X
  have nn : m+3≤n := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 large
  have lo : 4^n≤X := Nat.pow_log_le_self _ (by omega)
  have hi : X≤4^(n+1) := (Nat.lt_pow_succ_log_self (by decide) X).le
  have scale := (Nat.mul_le_mul_left ((n+1)*(32*b+1)) (mono hi)).trans (all (n+1) (by omega))
  rw [pow_succ] at scale
  have pi := (four_grid_prime_lower (n:=n) (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.monotone_primeCounting lo))
  apply Nat.le_of_mul_le_mul_left _ (show 0<32*n by omega)
  nlinarith only [scale,pi,Nat.zero_le (B X),Nat.zero_le (n*B X),Nat.zero_le (b*B X)]

theorem small_relative_prime_count {B : ℕ→ℕ}
    (bound : ∀ b : ℕ, ∀ᶠ X : ℕ in atTop, b*B X≤X.primeCounting) :
    Tendsto (fun X : ℕ => (B X:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro ε ep
  obtain ⟨b,big⟩ := exists_nat_gt ((1:ℝ)/ε)
  have cost := (div_lt_iff₀ ep).mp big
  filter_upwards [bound b,eventually_ge_atTop (2:ℕ)] with X hb hx
  have den : 0<(X.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have num : (b:ℝ)*(B X:ℝ) ≤ X.primeCounting := by exact_mod_cast hb
  apply (div_lt_iff₀ den).mpr
  apply lt_of_mul_lt_mul_left (a:=(b:ℝ)) _ (Nat.cast_nonneg _)
  nlinarith only [num,mul_lt_mul_of_pos_right cost den]

#print axioms four_grid_prime_lower
#print axioms prime_grid_interpolate
#print axioms small_relative_prime_count
end CunninghamChain.JonesFactorCounting
