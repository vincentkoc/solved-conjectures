import CunninghamJonesSubpowerEnvelope

/-! Any degree cutoff below every fixed power L^(1+1/k) admits one sublinear dyadic envelope. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

def degreeExcess (J : ℕ→ℕ) (L : ℕ) := Nat.log 2 (J L)+1-Nat.log 2 L

theorem cutoff_le_envelope {J : ℕ→ℕ} {L : ℕ} (lp : 0<L) :
    4096*J L≤L*2^(degreeEnvelope (degreeExcess J) (Nat.log 2 L)) := by
  let a := Nat.log 2 (J L)
  let n := Nat.log 2 L
  let e := degreeExcess J L
  have h : a+1≤n+e := by dsimp [e,degreeExcess,a,n];omega
  have cap : J L≤L*2^e := by
    calc
      _ ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
      _ ≤ 2^(n+e) := Nat.pow_le_pow_right (by decide) h
      _ ≤ _ := by rw [pow_add];exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ lp.ne')
  calc
    _ ≤ 4096*(L*2^e) := Nat.mul_le_mul_left _ cap
    _ = L*(4096*2^e) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (envelope_covers (degreeExcess J) L)

theorem excess_paid {J : ℕ→ℕ} {L K : ℕ} (cap : (J L)^K≤L^(K+1)) :
    K*degreeExcess J L≤Nat.log 2 L+2*K+1 := by
  by_cases pos : 0<J L
  · let a := Nat.log 2 (J L)
    let n := Nat.log 2 L
    have bounds : (2:ℕ)^(a*K) ≤ 2^((n+1)*(K+1)) := by
      rw [pow_mul,pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') _).trans
        (cap.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) L).le _))
    have ex := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp bounds
    change K*(a+1-n)≤n+2*K+1
    by_cases lo : n≤a+1
    · have add := Nat.sub_add_cancel lo
      nlinarith only [ex,congrArg (K*·) add]
    · rw [Nat.sub_eq_zero_of_le (by omega),mul_zero];omega
  · have z : J L=0 := by omega
    rw [degreeExcess,z]
    change K*(1-Nat.log 2 L)≤_
    have le := Nat.mul_le_mul_left K (Nat.sub_le 1 (Nat.log 2 L))
    omega

theorem excess_sublinear {J : ℕ→ℕ} (subpower : ∀ K : ℕ, 0<K →
    ∀ᶠ L : ℕ in atTop, (J L)^K≤L^(K+1)) :
    Tendsto (fun L : ℕ => (degreeExcess J L:ℝ)/(Nat.log 2 L:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps ep
  obtain ⟨K,large⟩ := exists_nat_gt (2/eps)
  have kp : 0<K := by exact_mod_cast ((by positivity : (0:ℝ)<2/eps).trans large)
  have scale := (div_lt_iff₀ ep).mp large
  filter_upwards [subpower K kp,log_two_tendsto.eventually_ge_atTop (2*K+1)] with L cap npos
  let n := Nat.log 2 L
  have np : 0<(n:ℝ) := by exact_mod_cast (by dsimp [n];omega : 0<n)
  have paid := excess_paid cap
  have bound : K*degreeExcess J L≤2*n := by dsimp [n];omega
  have rb : (K:ℝ)*degreeExcess J L≤2*n := by exact_mod_cast bound
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ np).mpr
  apply lt_of_mul_lt_mul_left (a:=(K:ℝ)) _ (Nat.cast_nonneg _)
  nlinarith only [rb,mul_lt_mul_of_pos_right scale np]

#print axioms cutoff_le_envelope
#print axioms excess_sublinear
end
end CunninghamChain.JonesFactorCounting
