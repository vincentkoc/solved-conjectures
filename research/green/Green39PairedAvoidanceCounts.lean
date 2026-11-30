import Green39PrimeBinomialProfile

/-!
# Pair-avoidance counts on a fixed-size slice

Two disjoint forbidden blocks have nonpositive avoidance covariance. Hockey-stick summation
controls the additional pairs contributed by the triangular overlap profile.
-/

open Finset Green39PrimeOverlapProfile Green39PrimeBinomialProfile
open scoped Pointwise

namespace Green39PairedAvoidanceCounts

theorem disjoint_count (u m k : ℕ) :
    u.choose k*(u+2*m).choose k ≤ (u+m).choose k*(u+m).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases fit : k<u
    · have prod : (u-k)*(u+2*m-k) ≤ (u+m-k)*(u+m-k) := by
        have hu : k≤u := by omega
        have hm : k≤u+m := by omega
        have h2 : k≤u+2*m := by omega
        zify [hu,hm,h2];nlinarith [sq_nonneg (m:ℤ)]
      have step := Nat.mul_le_mul ih prod
      apply Nat.le_of_mul_le_mul_right (c := (k+1)*(k+1)) _ (by positivity)
      calc
        _ = (u.choose (k+1)*(k+1))*((u+2*m).choose (k+1)*(k+1)) := by ring
        _ = (u.choose k*(u+2*m).choose k)*((u-k)*(u+2*m-k)) := by
          rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq];ring
        _ ≤ _ := step
        _ = ((u+m).choose k*(u+m-k))*((u+m).choose k*(u+m-k)) := by ring
        _ = _ := by rw [← Nat.choose_succ_right_eq];ring
    · simp [Nat.choose_eq_zero_of_lt (show u<k+1 by omega)]

private theorem hockey (u m k : ℕ) :
    (∑ i ∈ range m, (u+i).choose k) ≤ (u+m).choose (k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← Nat.add_assoc, Nat.choose_succ_succ]
    exact (Nat.add_le_add_right ih _).trans_eq (Nat.add_comm ..)

private theorem shifted (f : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range m, f (i+1)) ≤ f m + ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, sum_range_succ (f := f)]; omega

theorem triangle_bound (u m k : ℕ) :
    ramps m (fun j => (u+j).choose k) ≤ (u+m).choose k+2*(u+m).choose (k+1) := by
  unfold ramps
  rw [sum_add_distrib]
  have h := shifted (fun j => (u+j).choose k) m
  have j := hockey u m k
  dsimp only at h ⊢
  omega

theorem pairs {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    (k : ℕ) : (∑ z : ZMod p, (p-2*T.card+T.addConvolution (-T) z).choose k) ≤
      p*(p-2*T.card).choose k + (p-T.card).choose k + 2*(p-T.card).choose (k+1) := by
  have a := binomial hp T fit (p-2*T.card) k
  have b := triangle_bound (p-2*T.card) T.card k
  have id : p-2*T.card+T.card=p-T.card := by omega
  rw [id] at b
  have fac := Nat.mul_le_mul_right ((p-2*T.card).choose k) (Nat.sub_le p (2*T.card))
  omega

#print axioms disjoint_count
#print axioms pairs

end Green39PairedAvoidanceCounts
