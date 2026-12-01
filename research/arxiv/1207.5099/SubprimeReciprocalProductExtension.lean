import SubprimeReciprocalProductGap

/-! Extending a partly bounded collection of reciprocal-product factors. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

open scoped BigOperators

theorem next_factor_bound {τ : Type*} [Fintype τ] (s : Finset τ) (v : τ → ℕ)
    {Q m : ℕ} (hQ : 0 < Q) (hm : 0 < m) (hv : ∀ i, 0 < v i)
    (hd : ∀ i ∈ s, v i ∣ Q) (hne : ∃ i, i ∉ s)
    (hout : ∀ i ∉ s, m ≤ v i) (hfull : ∑ i, (1 : ℚ) / v i = 1) :
    m ≤ Fintype.card τ * Q := by
  classical
  let t := Finset.univ \ s
  obtain ⟨i, hi⟩ := hne
  have hit : i ∈ t := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
  have hsplit : (∑ j ∈ t, (1 : ℚ) / v j) + (∑ j ∈ s, (1 : ℚ) / v j) = 1 := by
    calc
      _ = ∑ j, (1 : ℚ) / v j := Finset.sum_sdiff (f := fun j => (1 : ℚ) / v j) (Finset.subset_univ s)
      _ = 1 := hfull
  have hpos : 0 < ∑ j ∈ t, (1 : ℚ) / v j := by
    apply Finset.sum_pos
    · intro j _
      exact div_pos one_pos (by exact_mod_cast hv j)
    · exact ⟨i, hit⟩
  have hgap := denominator_gap s v hQ hd (by linarith only [hsplit,hpos])
  have hsum : (m : ℚ) * (∑ j ∈ t, (1 : ℚ) / v j) ≤ Fintype.card τ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j ∈ t, (1 : ℚ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hle : (m : ℚ) ≤ v j := by exact_mod_cast hout j (Finset.mem_sdiff.mp hj).2
        simpa [div_eq_mul_inv] using (div_le_one (by exact_mod_cast hv j : (0 : ℚ) < v j)).mpr hle
      _ ≤ Fintype.card τ := by simpa using (show (t.card : ℚ) ≤ Fintype.card τ by exact_mod_cast Finset.card_le_univ t)
  have hrat : (m : ℚ) ≤ (Fintype.card τ : ℚ) * Q := calc
    _ = (m : ℚ) * 1 := (mul_one _).symm
    _ ≤ m * (Q * (1 - ∑ j ∈ s, (1 : ℚ) / v j)) := by gcongr
    _ = (m * (∑ j ∈ t, (1 : ℚ) / v j)) * Q := by
      rw [show 1 - (∑ j ∈ s, (1 : ℚ) / v j) = ∑ j ∈ t, (1 : ℚ) / v j by linarith only [hsplit]]
      ring
    _ ≤ _ := by gcongr
  exact_mod_cast hrat

#print axioms Arxiv.«1207.5099».CycleHeight.next_factor_bound

end Arxiv.«1207.5099».CycleHeight
