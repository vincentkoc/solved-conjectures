import Green51TriplePowerHyperplanes
import Green51HyperplaneSecondaryBounds

/-! # Two-sided logarithmic estimates for the guaranteed counts at triple powers -/

open scoped Pointwise

open Finset Filter Green50Downsets Green51PopularLayers Green51PopularHyperplanes Green51UnevenAddresses Green53ParityThreshold
open scoped Classical Topology
namespace Green51CircuitQuantization

theorem triple_log (d : ℕ) : Nat.log 2 (3*2^d)=d+1 := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_succ];omega
  · rw [pow_succ,pow_succ]; have pos : 0<2^d := by positivity
    omega

theorem sublog_budget {d : ℕ} (hd : 1≤d) : Nat.clog 2 (64*(d+1))≤Nat.log 2 d+8 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).2
  have lo := Nat.lt_pow_succ_log_self (by decide : 1<2) d
  rw [pow_succ] at lo
  rw [pow_add]
  norm_num
  omega

theorem triple_value {d : ℕ} (hd : 16≤d) :
    2^(3*2^d)<2*denominator d*value (3*2^d) 1 := by
  let n := 3*2^d
  by_contra! small
  have pass : permits n 1 (value n 1+1) := by
    intro A half
    obtain ⟨H,rank,all⟩ := triple_power_hyperplane hd A half
    refine ⟨H,rank,?_⟩
    intro z hz
    by_contra! lo
    have cap : (representatives A z).card≤value n 1 := by omega
    have l := Nat.mul_le_mul_left (2*denominator d) cap
    exact (not_lt_of_ge (l.trans small)) (all z hz)
  have bad := greatest pass
  omega

theorem second_family {d : ℕ} (hd : 16≤d) :
    2*(d:ℝ)-(Nat.log 2 d:ℝ)-9≤reduction (3*2^d) ∧ reduction (3*2^d)≤2*d+5 := by
  let n := 3*2^d
  let c := Nat.clog 2 (64*(d+1))
  obtain ⟨tcap,big,eq,space⟩ := denominator_bounds hd
  have lp := exponential_reserve hd
  have hn : 32≤n := by dsimp [n];omega
  have low := low_reduction hn (triple_value hd).le
  have sum : (denominator d:ℝ)+spanLoss d=n+1 := by exact_mod_cast eq
  have csmall : c≤d := (Nat.clog_le_iff_le_pow (by decide)).2 lp
  have loss : spanLoss d+c=2*d := by change 2*d-c+c=2*d;omega
  have lost : (spanLoss d:ℝ)+c=2*d := by exact_mod_cast loss
  have est : (c:ℝ)≤Nat.log 2 d+8 := by exact_mod_cast sublog_budget (show 1≤d by omega)
  have high := (outer_window hn).2
  rw [show Nat.log 2 n=d+1 from triple_log d,Nat.cast_add,Nat.cast_one] at high
  constructor <;> linarith

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.triple_log
#print axioms Green51CircuitQuantization.sublog_budget
#print axioms Green51CircuitQuantization.triple_value
#print axioms Green51CircuitQuantization.second_family
