import Mathlib.Tactic

/-! A finite-prefix sum-of-squares identity for a first-order all-pass
filter. Its input and state account for the full output energy. -/
namespace Erdos478.BinomialReadout
open Finset

noncomputable def memory (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x n+a*memory a x n

noncomputable def filtered (a : ℝ) (x : ℕ → ℝ) (n : ℕ) :=
  a*x n-(1-a^2)*memory a x n

theorem conserved_step (a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (filtered a x n)^2+(1-a^2)*(memory a x (n+1))^2=(x n)^2+(1-a^2)*(memory a x n)^2 := by
  simp only [filtered,memory]
  ring

theorem prefix_identity (a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i∈range n,(filtered a x i)^2)+(1-a^2)*(memory a x n)^2=∑ i∈range n,(x i)^2 := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith [conserved_step a x n]

theorem prefix_contraction {a : ℝ} (lo : 0≤a) (hi : a≤1) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i∈range n,(filtered a x i)^2)≤∑ i∈range n,(x i)^2 := by
  have nonneg : 0≤(1-a^2)*(memory a x n)^2 :=
    mul_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+a by linarith)]) (sq_nonneg _)
  linarith [prefix_identity a x n]

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.memory
#print axioms Erdos478.BinomialReadout.filtered
#print axioms Erdos478.BinomialReadout.conserved_step
#print axioms Erdos478.BinomialReadout.prefix_identity
#print axioms Erdos478.BinomialReadout.prefix_contraction
