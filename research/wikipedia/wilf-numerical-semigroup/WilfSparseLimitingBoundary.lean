import WilfSparseNonmaximalBoundary

/-! The limiting least normalized sporadic count below maximal embedding dimension. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open AddSubmonoid Filter Topology

def ratios (m C : ℕ) : Set ℝ := {r | ∃ S : AddSubmonoid ℕ, IsNumericalSemigroup S ∧ m∈S ∧
  (∀ x,0 < x → x∈S → m ≤ x) ∧ embeddingDim S < m ∧ C ≤ conductor S ∧ 0 < conductor S ∧
  r=(m:ℝ)*sporadicCount S/conductor S}

noncomputable def tailInf (m C : ℕ) : ℝ := sInf (ratios m C)

theorem boundary_value {m : ℕ} (hm : 3 ≤ m) (C : ℕ) : (3/2:ℝ)∈ratios m C := by
  let h := C+2
  obtain ⟨S,hS,hmem,hmin,hc,he,hn,_⟩ := Boundary.sharp_family hm (show 2 ≤ h by dsimp [h]; omega)
  have hhpos : 0 < h := by dsimp [h]; omega
  have hfac : 0 < 2*m := by omega
  have hp : 0 < conductor S := hc ▸ Nat.mul_pos hfac hhpos
  have hle : C ≤ conductor S := by rw [hc]; exact (show C ≤ h by dsimp [h]; omega).trans (Nat.le_mul_of_pos_left h hfac)
  refine ⟨S,hS,hmem,hmin,by omega,hle,hp,?_⟩
  rw [eq_div_iff (by exact_mod_cast hp.ne')]
  rw [hc,hn]
  push_cast
  ring

theorem tail_bounds {m C : ℕ} (hm : 3 ≤ m) (hC : 0 < C) :
    (3/2:ℝ)-(3*m/2)/C ≤ tailInf m C ∧ tailInf m C ≤ 3/2 := by
  have hmem := boundary_value hm C
  have hlow (x : ℝ) (hx : x∈ratios m C) : (3/2:ℝ)-(3*m/2)/C ≤ x := by
    obtain ⟨S,hS,hms,_,he,hc,hpos,rfl⟩ := hx
    have hv : (3:ℝ)*conductor S ≤ 2*m*sporadicCount S+3*m := by
      exact_mod_cast nonmaximal_lower hS (show 0 < m by omega) hms he
    have hcr : 0 < (conductor S:ℝ) := by exact_mod_cast hpos
    have hr : 0 < (C:ℝ) := by exact_mod_cast hC
    have hle : (C:ℝ) ≤ conductor S := by exact_mod_cast hc
    calc
      _ ≤ 3/2-(3*(m:ℝ)/2)/conductor S := by
        apply sub_le_sub_left
        exact div_le_div_of_nonneg_left (by positivity) hr hle
      _ ≤ _ := by
        apply (le_div_iff₀ hcr).mpr
        rw [sub_mul,div_mul_cancel₀ _ hcr.ne']
        linarith
  exact ⟨le_csInf ⟨_,hmem⟩ hlow,csInf_le ⟨_,hlow⟩ hmem⟩

theorem tail_limit {m : ℕ} (hm : 3 ≤ m) : Tendsto (tailInf m) atTop (𝓝 (3/2:ℝ)) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (3*(m:ℝ)/2)
  have hl : Tendsto (fun C : ℕ => (3/2:ℝ)-(3*m/2)/C) atTop (𝓝 (3/2:ℝ)) := by
    simpa using h.const_sub (3/2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with C hC using (tail_bounds hm hC).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with C hC using (tail_bounds hm hC).2

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.tail_bounds
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.tail_limit

end WilfNumericalSemigroupConjecture.SparseDefect
