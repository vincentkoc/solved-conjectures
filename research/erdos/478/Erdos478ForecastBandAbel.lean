import Erdos478ReciprocalPrimeMass

/-! # Partial summation with a vanishing lower-endpoint error -/

namespace Erdos478.CollisionPatterns
open Finset Filter Real Topology BandWeights
noncomputable section

/-- A lower bound on all cumulative differences from index k onwards controls
every weighted band starting at k. Only the discrepancy at k enters the error. -/
theorem weighted_band {a b w : ℕ → ℝ} (anti : Antitone w) (nn : ∀ i, 0≤w i) {k : ℕ}
    (h : ∀ j, k≤j → (∑ i∈range j, b i)≤∑ i∈range j, a i) (m : ℕ) :
    (∑ i∈range m, b (k+i)*w (k+i))≤(∑ i∈range m, a (k+i)*w (k+i))+
      ((∑ i∈range k, a i)-(∑ i∈range k, b i))*w k := by
  let D (j : ℕ) := (∑ i∈range j, a i)-(∑ i∈range j, b i)
  have strong (n : ℕ) : (∑ i∈range n, b (k+i)*w (k+i))+D (k+n)*w (k+n)≤
      (∑ i∈range n, a (k+i)*w (k+i))+D k*w k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have less := mul_le_mul_of_nonneg_left (anti (Nat.le_succ (k+n)))
        (sub_nonneg.mpr (h (k+n+1) (by omega)))
      change D (k+n+1)*w (k+n+1)≤D (k+n+1)*w (k+n) at less
      have step : D (k+n+1)=D (k+n)+a (k+n)-b (k+n) := by simp only [D,sum_range_succ]; ring
      rw [step] at less
      simp only [sum_range_succ,Nat.add_succ,step]
      linarith only [ih,less]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h (k+m) (by omega))) (nn _))).trans (strong m)

theorem band_weight_integral (k m : ℕ) :
    log (log (4+k+m))-log (log (4+k))≤(∑ i∈range m, logWeight (4+(k+i:ℕ))) ∧
    (∑ i∈range m, logWeight (4+(k+i:ℕ)))≤log (log (3+k+m))-log (log (3+k)) := by
  have ant (x : ℝ) (hx : 2≤x) : AntitoneOn logWeight (Set.Icc x (x+m)) :=
    logWeight_anti.mono (fun _ h => hx.trans h.1)
  have K : 0≤(k:ℝ) := Nat.cast_nonneg _
  have M : 0≤(m:ℝ) := Nat.cast_nonneg _
  constructor
  · rw [← logWeight_integral (a:=4+k) (b:=4+k+m) (by linarith) (by linarith)]
    convert (ant (4+k) (by linarith)).integral_le_sum using 2 with i
    push_cast
    ring_nf
  · have bound := (ant (3+k) (by linarith)).sum_le_integral
    rw [logWeight_integral (by linarith) (by linarith)] at bound
    convert bound using 2 with i
    push_cast
    ring_nf

theorem log_weight_boundary (k : ℕ) : (k:ℝ)*logWeight (4+k)≤1/log (4+k) := by
  have t : 1<(4:ℝ)+k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have l := log_pos t
  rw [logWeight,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (mul_pos (by linarith) l) l]
  nlinarith only [l]

#print axioms weighted_band
#print axioms band_weight_integral
#print axioms log_weight_boundary
end
end Erdos478.CollisionPatterns
