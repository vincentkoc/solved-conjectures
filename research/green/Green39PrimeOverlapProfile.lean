import Green39PollardSums

/-!
# The overlap profile of a fixed template in prime order

Pollard bounds the excess above every level by the two-sided triangular profile.
-/

open Finset Green39TruncatedConvolution Green39PollardSums
open scoped Pointwise

namespace Green39PrimeOverlapProfile

theorem excess {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (t : ℕ) : ∑ z : ZMod p, (T.addConvolution (-T) z - t) ≤ (T.card-t)^2 := by
  have cap (z : ZMod p) : T.addConvolution (-T) z ≤ T.card := addConvolution_le_card_left
  by_cases hi : T.card≤t
  · simp only [Nat.sub_eq_zero_of_le ((cap _).trans hi), sum_const_zero, zero_le]
  have te : t≤T.card := by omega
  have balance : (∑ z : ZMod p, (T.addConvolution (-T) z-t))+mass t T (-T) = T.card*T.card := by
    unfold mass
    rw [← sum_add_distrib]
    calc
      _ = ∑ z : ZMod p, T.addConvolution (-T) z := by
        apply sum_congr rfl; intro z _; omega
      _ = _ := by simpa using total T (-T)
  by_cases zero : t=0
  · subst t; simpa [mass, pow_two] using balance.le
  have h := pollard hp T (-T) (by omega : 0<t) te (by simpa using te)
  rw [card_neg, min_eq_right (by omega)] at h
  have diff : t≤T.card+T.card := by omega
  zify [te, diff] at *
  nlinarith [h]

/-- Evaluating a test function on two ramps of heights 0,…,m−1 and 1,…,m. -/
def ramps (m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range m, (f i + f (i+1))

theorem ramp_excess (m t : ℕ) : ramps m (fun n => n-t) = (m-t)^2 := by
  induction m with
  | zero => simp [ramps]
  | succ m ih =>
    unfold ramps at ih ⊢
    rw [sum_range_succ, ih]
    change (m-t)^2 + ((m-t)+(m+1-t)) = (m+1-t)^2
    by_cases ht : t ≤ m
    · have d : m+1-t=(m-t)+1 := by omega
      simp only [d]; ring
    · have a : m-t=0 := by omega
      have b : m+1-t=0 := by omega
      simp [a,b]

#print axioms excess
#print axioms ramp_excess

end Green39PrimeOverlapProfile
