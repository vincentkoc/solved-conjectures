import Green51UniformHyperplaneMinimax

/-! # The effective hyperplane denominator and its first logarithmic subsequence -/

open scoped Pointwise

open Finset Filter Green50Downsets Green51PopularLayers Green51PopularHyperplanes Green51UnevenAddresses Green53ParityThreshold Module
open scoped Classical Topology
namespace Green51CircuitQuantization

noncomputable def reduction (n : ℕ) : ℝ := n-(2:ℝ)^n/(2*value n 1)
noncomputable def secondary (n : ℕ) : ℝ := reduction n/(Nat.log 2 n:ℝ)

theorem value_positive {n : ℕ} (hn : 32≤n) : 0<value n 1 := by
  have low := lower_value hn
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,mul_zero] at low
  exact (not_le_of_gt (by positivity : 0<2^n)) low

theorem low_reduction {n D : ℕ} (hn : 32≤n) (low : 2^n≤2*D*value n 1) :
    (n:ℝ)-D≤reduction n := by
  have pos : 0<(value n 1:ℝ) := by exact_mod_cast value_positive hn
  have r : (2:ℝ)^n≤2*D*value n 1 := by exact_mod_cast low
  have := (div_le_iff₀ (by positivity : (0:ℝ)<2*value n 1)).mpr (by linarith only [r] :
    (2:ℝ)^n≤D*(2*value n 1))
  dsimp [reduction]
  linarith

theorem high_reduction {n D : ℕ} (hn : 32≤n) (high : 2*D*value n 1≤2^n) :
    reduction n≤(n:ℝ)-D := by
  have pos : 0<(value n 1:ℝ) := by exact_mod_cast value_positive hn
  have r : 2*(D:ℝ)*value n 1≤(2:ℝ)^n := by exact_mod_cast high
  have := (le_div_iff₀ (by positivity : (0:ℝ)<2*value n 1)).mpr (by linarith only [r] :
    (D:ℝ)*(2*value n 1)≤(2:ℝ)^n)
  dsimp [reduction]
  linarith

theorem outer_window {n : ℕ} (hn : 32≤n) :
    (Nat.log 2 n:ℝ)-1≤reduction n ∧ reduction n≤2*(Nat.log 2 n:ℝ)+3 := by
  have logle : Nat.log 2 n≤n+1 := (Nat.log_le_self _ _).trans (Nat.le_succ _)
  have low := low_reduction hn (lower_value hn)
  rw [Nat.cast_sub logle,Nat.cast_add,Nat.cast_one] at low
  have big := (parameters hn).1
  have h1 : 2*Nat.clog 2 n≤n := by omega
  have h2 : 1≤n-2*Nat.clog 2 n := by omega
  have high := high_reduction hn (by simpa using upper_value hn 1)
  rw [Nat.cast_sub h2,Nat.cast_sub h1,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at high
  have h3 : Nat.clog 2 n≤Nat.log 2 n+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).2 (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have c : (Nat.clog 2 n:ℝ)≤Nat.log 2 n+1 := by exact_mod_cast h3
  constructor <;> linarith

theorem first_family {d : ℕ} (hd : 5≤d) :
    (d:ℝ)-1≤reduction (2^d+d) ∧ reduction (2^d+d)≤d := by
  let n := 2^d+d
  have pow : 2^5≤2^d := Nat.pow_le_pow_right (by decide) hd
  have hn : 32≤n := by change 32≤2^d+d;norm_num at pow;omega
  have lo := (outer_window hn).1
  rw [show Nat.log 2 n=d from address_log d] at lo
  refine ⟨lo,?_⟩
  have eq : n=2^d+d+0 := by simp [n]
  let A := Green51AddressPopularity.input d 0 eq
  have card := Green51AddressPopularity.input_card d 0 eq
  obtain ⟨H,dim,ok⟩ := at_value n 1 A card.ge
  obtain ⟨z,hz,cap⟩ := Green51AddressPopularity.witness d 0 eq H (b:=1) dim
  have high : 2*2^d*(representatives A z).card≤2^n := by simpa [A] using cap
  have hi := high_reduction hn ((Nat.mul_le_mul_left (2*2^d) (ok _ hz)).trans high)
  simpa [n] using hi

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.reduction
#print axioms Green51CircuitQuantization.secondary
#print axioms Green51CircuitQuantization.value_positive
#print axioms Green51CircuitQuantization.low_reduction
#print axioms Green51CircuitQuantization.high_reduction
#print axioms Green51CircuitQuantization.outer_window
#print axioms Green51CircuitQuantization.first_family
