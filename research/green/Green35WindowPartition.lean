import Green35WindowMass

/-! Recovering an admissible bin vector from an integrable density. -/
namespace Green35Window
open MeasureTheory Finset
open scoped Convolution

private def bin (u w : ℝ) (i : ℕ) := Set.Ioc (u+i*w) (u+(i+1)*w)

private theorem index_eq {u w x : ℝ} (hw : 0 < w) {i j : ℕ}
    (hi : x ∈ bin u w i) (hj : x ∈ bin u w j) : i = j := by
  obtain ⟨hi1,hi2⟩ := hi
  obtain ⟨hj1,hj2⟩ := hj
  rcases lt_trichotomy i j with h|h|h
  · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right le hw.le]
  · exact h
  · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right le hw.le]

private theorem sum_pieces_le {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (n : ℕ)
    (u : ℝ) {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (∑ i : Fin n, (bin u w i.val).indicator f t) ≤ f t := by
  classical
  by_cases hit : ∃ i : Fin n, t ∈ bin u w i.val
  · obtain ⟨i,hi⟩ := hit
    rw [sum_eq_single i,Set.indicator_of_mem hi]
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hj => hji (Fin.ext (index_eq hw hj hi))) _
    · simp
  · rw [sum_eq_zero (fun i _ => Set.indicator_of_notMem (fun hi => hit ⟨i,hi⟩) _)]
    exact hf0 t

/-- The bin integrals add up to the mass of the interval. Endpoints in the
partition use `Ioc`, including the same convention as the oriented integral. -/
theorem partition_profile {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : Integrable f)
    (hf0 : ∀ t, 0 ≤ f t) (u : ℝ) {d : ℝ} (hd : 0 < d) {M : ℝ}
    (bound : ∀ᵐ x, (f ⋆ f) x ≤ M) :
    ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧
      (∑ i, p i) = (∫ t in u..(u+d), f t) ∧ WindowCap p (d*M) := by
  let w := d/n
  let g (i : Fin n) := (bin u w i.val).indicator f
  let edge (i : ℕ) := u+i*w
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have hw : 0 < w := div_pos hd npos
  have hnw : (n:ℝ)*w=d := by dsimp [w];field_simp
  have gint (i : Fin n) : Integrable (g i) := hf.indicator measurableSet_Ioc
  have gpos (i : Fin n) (t : ℝ) : 0 ≤ g i t := Set.indicator_nonneg (fun x _ => hf0 x) _
  refine ⟨fun i => ∫ t, g i t, fun i => integral_nonneg (gpos i), ?_, ?_⟩
  · have mass (i : Fin n) : (∫ t, g i t) = ∫ t in edge i.val..edge (i.val+1), f t := by
      rw [intervalIntegral.integral_of_le (by dsimp [edge]; push_cast; linarith)]
      simpa [g,bin,edge,Nat.cast_add,Nat.cast_one] using
        (integral_indicator (f:=f) (show MeasurableSet (bin u w i.val) from measurableSet_Ioc))
    simp_rw [mass]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ t in edge i..edge (i+1), f t)]
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hf.intervalIntegrable)]
    simp [edge,hnw]
  · intro l h
    have supp (i : Fin n) : Function.support (g i) ⊆
        Set.Icc (u+i.val*w) (u+(i.val+1)*w) := by
      intro t ht
      have mem : t ∈ bin u w i.val := by
        by_contra out
        exact ht (Set.indicator_of_notMem out _)
      exact ⟨mem.1.le, mem.2⟩
    have b := windowMass_le_integral gint hf gpos (sum_pieces_le hf0 n u hw) u hw supp bound l h
    apply (mul_le_mul_of_nonneg_left b npos.le).trans_eq
    calc
      _ = (h+1:ℝ)*(((n:ℝ)*w)*M) := by ring
      _ = _ := by rw [hnw]

#print axioms partition_profile
end Green35Window
