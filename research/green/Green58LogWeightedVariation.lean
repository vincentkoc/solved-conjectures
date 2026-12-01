import Green58FiniteProfileStability

/-! Total variation and Pearson divergence for the reflected prime residue laws. -/

namespace Green58LogWeightedVariation
open Finset Real Green58PrimeProfileDefect Green58WeightedProfileBudget
open scoped Classical
noncomputable section

def variation (A B : Finset ℕ) (p : ℕ) : ℝ :=
  if h : p=0 then 0 else
    haveI : NeZero p := ⟨h⟩
    (∑ r : ZMod p, |mixed A B p r-1/p|)/2

def total (A B : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ p ∈ Q.primesLE, log p/p * variation A B p

theorem local_bound (A B : Finset ℕ) (a : A.Nonempty) (b : B.Nonempty) (p : ℕ) [NeZero p] :
    4*variation A B p^2 ≤ defect A B p := by
  rw [local_identity A B a b]
  simp only [variation, dif_neg (NeZero.ne p)]
  have c := sq_sum_le_card_mul_sum_sq (s:=(univ : Finset (ZMod p))) (f:=fun r => |mixed A B p r-1/p|)
  simp only [card_univ,ZMod.card,sq_abs] at c
  linarith only [c, show 4*((∑ r : ZMod p, |mixed A B p r-1/p|)/2)^2 =
    (∑ r : ZMod p, |mixed A B p r-1/p|)^2 by ring]

theorem weighted_bound (A B : Finset ℕ) (a : A.Nonempty) (b : B.Nonempty) (Q : ℕ) :
    4*(total A B Q)^2 ≤ logWeight Q*discrepancy A B Q := by
  let w := fun p : ℕ => log p/p
  have w0 (p : ℕ) : 0≤w p := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=Q.primesLE)
    (r:=fun p => 2*(w p*variation A B p)) (f:=w) (g:=fun p => w p*defect A B p)
    (fun p _ => w0 p) (fun p hp => by
      let _ : NeZero p := ⟨(Nat.prime_of_mem_primesLE hp).ne_zero⟩
      exact mul_nonneg (w0 p) (nonneg A B a b p)) (fun p hp => by
      let _ : NeZero p := ⟨(Nat.prime_of_mem_primesLE hp).ne_zero⟩
      have z := mul_le_mul_of_nonneg_left (local_bound A B a b p) (sq_nonneg (w p))
      nlinarith only [z])
  rw [← mul_sum] at h
  change (2*total A B Q)^2 ≤ logWeight Q*discrepancy A B Q at h
  linarith only [h,show (2*total A B Q)^2 = 4*(total A B Q)^2 by ring]

theorem normalized (A B : Finset ℕ) (a : A.Nonempty) (b : B.Nonempty) (Q : ℕ)
    (weight : 0<logWeight Q) :
    4*(total A B Q/logWeight Q)^2 ≤ discrepancy A B Q/logWeight Q := by
  have h := weighted_bound A B a b Q
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos weight)).mpr
  calc
    _ ≤ logWeight Q*discrepancy A B Q := h
    _ = _ := by field_simp

#print axioms Green58LogWeightedVariation.variation
#print axioms Green58LogWeightedVariation.total
#print axioms Green58LogWeightedVariation.local_bound
#print axioms Green58LogWeightedVariation.weighted_bound
#print axioms Green58LogWeightedVariation.normalized

end
end Green58LogWeightedVariation
