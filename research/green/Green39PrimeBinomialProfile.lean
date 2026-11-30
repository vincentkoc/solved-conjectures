import Green39DiscreteConvexTests
import Green39PrimeOverlapProfile

/-!
# Binomial tests of the prime cyclic overlap profile

For every uniform sample size the sum of the pair-avoidance counts is bounded by
the value on two triangular ramps and the remaining zero shifts.
-/

open Finset Green39DiscreteConvexTests Green39PrimeOverlapProfile
open scoped Pointwise

namespace Green39PrimeBinomialProfile

private abbrev Cells (p m : ℕ) := Fin (p-2*m) ⊕ (Fin m ⊕ Fin m)

private def height {p m : ℕ} : Cells p m → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun i => i.val) (fun i => i.val+1))

private theorem eval_height (p m : ℕ) (f : ℕ → ℕ) :
    (∑ i : Cells p m, f (height i)) = (p-2*m)*f 0 + ramps m f := by
  simp only [Fintype.sum_sum_type, height, Sum.elim_inl, Sum.elim_inr, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, ramps, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i => f (i+1))]

theorem binomial {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (u k : ℕ) : (∑ z : ZMod p, (u + T.addConvolution (-T) z).choose k) ≤
      (p-2*T.card)*u.choose k + ramps T.card (fun r => (u+r).choose k) := by
  let m := T.card
  have bound (j : Cells p m) : height j ≤ m := by
    rcases j with j | j
    · simp [height]
    · rcases j with j | j
      · exact j.isLt.le
      · exact j.isLt
  have size : Fintype.card (ZMod p) = Fintype.card (Cells p m) := by
    simp only [Cells, ZMod.card, Fintype.card_sum, Fintype.card_fin]
    dsimp [m]; omega
  have shape (t : ℕ) := eval_height p m (fun n => n-t)
  have tails (t : ℕ) :
      (∑ z : ZMod p, (T.addConvolution (-T) z-t)) ≤ ∑ j : Cells p m, (height j-t) := by
    rw [shape, ramp_excess]
    simpa only [Nat.zero_sub, mul_zero, zero_add] using excess hp T fit t
  have h := choose_compare (fun z => T.addConvolution (-T) z) (@height p m) m
    (fun _ => addConvolution_le_card_left) bound size tails u k
  simpa only [eval_height p m (fun n => (u+n).choose k), Nat.add_zero] using h

#print axioms binomial

end Green39PrimeBinomialProfile
