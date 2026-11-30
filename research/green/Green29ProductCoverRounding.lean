import Green29FiniteCoverCertificate

/-! Tensoring fractional covering weights and rounding on the Cartesian power. -/

namespace Green29ProductCoverRounding

open Finset Green29WeightedCoverRounding Green29FiniteCoverCertificate

variable {X J : Type*} [Fintype J]

/-- Product distribution on a Cartesian power of labels. -/
def weight (d : ℕ) (w : J → ℝ) (j : Fin d → J) : ℝ := ∏ i, w (j i)

theorem normalized (d : ℕ) (w : J → ℝ) (ws : ∑ j, w j=1) :
    ∑ j : Fin d → J, weight d w j = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : Fin d) (j : J) => w j)]
  simp [ws]

theorem tensor {d : ℕ} (r : X → J → Prop) [DecidableRel r] [DecidableEq J]
    (w : J → ℝ) (S : Finset X) {p : ℝ} (pn : 0 ≤ p) (h : Heavy S r w p) :
    Heavy (Fintype.piFinset fun _ : Fin d => S) (fun x j : _ => ∀ i, r (x i) (j i))
      (weight d w) (p^d) := by
  classical
  intro x hx
  have eq (j : Fin d → J) :
      (∏ i, if r (x i) (j i) then w (j i) else 0) =
      if ∀ i, r (x i) (j i) then weight d w j else 0 := by
    by_cases good : ∀ i, r (x i) (j i)
    · simp [good,weight]
    · rw [if_neg good]
      obtain ⟨i,hi⟩ := not_forall.mp good
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  calc
    p^d = ∏ _ : Fin d, p := by simp
    _ ≤ ∏ i : Fin d, ∑ j : J, if r (x i) j then w j else 0 := by
      exact prod_le_prod (fun _ _ => pn) (fun i _ => h (x i) (Fintype.mem_piFinset.mp hx i))
    _ = _ := by rw [Fintype.prod_sum]; exact sum_congr rfl (fun j _ => eq j)

/-- At most this many product sets cover the full Cartesian power. The factor
apart from `⌈K^d⌉` grows at most linearly in the dimension. -/
theorem cover [Nonempty J] [DecidableEq J] (S : Finset X) (r : X → J → Prop)
    [DecidableRel r] (w : J → ℝ) (wn : ∀ j, 0 ≤ w j) (ws : ∑ j, w j=1)
    {K : ℝ} (hK : 1 ≤ K) (h : Heavy S r w K⁻¹) (d : ℕ) :
    ∃ C : Finset (Fin d → J), C.card ≤ ⌈K^d⌉₊*(S.card*d+1) ∧
      ∀ x ∈ Fintype.piFinset (fun _ : Fin d => S), ∃ j ∈ C, ∀ i, r (x i) (j i) := by
  classical
  let R (x : Fin d → X) (j : Fin d → J) := ∀ i, r (x i) (j i)
  have heavy : Heavy (Fintype.piFinset fun _ : Fin d => S) R (weight d w) (K^d)⁻¹ := by
    simpa only [inv_pow] using tensor (d := d) r w S (inv_nonneg.mpr (by linarith)) h
  apply full _ R _ (fun j => prod_nonneg (fun i _ => wn (j i))) (normalized d w ws)
    (one_le_pow₀ hK) heavy
  rw [Fintype.card_piFinset_const,pow_succ, pow_mul]
  have a := Nat.pow_le_pow_left (show S.card < 2^S.card from Nat.lt_two_pow_self).le d
  have b := Nat.two_pow_pos (S.card*d)
  rw [pow_mul] at b
  omega

end Green29ProductCoverRounding

#print axioms Green29ProductCoverRounding.weight
#print axioms Green29ProductCoverRounding.normalized
#print axioms Green29ProductCoverRounding.tensor
#print axioms Green29ProductCoverRounding.cover
