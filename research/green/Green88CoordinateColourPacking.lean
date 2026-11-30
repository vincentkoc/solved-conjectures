import Green88ComparableSliceSecants

/-! Counting projection colours on a finite rectangular grid. -/

namespace Green88CoordinateColourPacking

open Green88QuadraticGradientColours

theorem card_le {S : Finset Point} (B : Fin 3 → Finset ℝ)
    (hB : ∀ x ∈ S, ∀ i, x i ∈ B i) (col : Point → Colour)
    (inj : ∀ x ∈ S, ∀ y ∈ S, col x = col y → x (col x).1 = y (col x).1 → x = y) :
    S.card ≤ 2 * ∑ i, (B i).card := by
  classical
  let f (x : Point) : Σ _ : Colour, ℝ := ⟨col x, x (col x).1⟩
  let T := Finset.univ.sigma (fun c : Colour => B c.1)
  have bound : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hB x hx _⟩
    · intro x hx y hy h
      have hc : col x = col y := congrArg Sigma.fst h
      have hv : x (col x).1 = y (col y).1 := congrArg (fun p : Σ _ : Colour, ℝ => p.2) h
      exact inj x hx y hy hc (by simpa [hc] using hv)
  simpa [T, Finset.card_sigma, Fintype.sum_prod_type, ← Finset.mul_sum,
    Nat.mul_comm, two_mul, Finset.sum_add_distrib] using bound

end Green88CoordinateColourPacking

#print axioms Green88CoordinateColourPacking.card_le
