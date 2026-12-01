import Green4AdjacentFamilySizes

/-! # The unique optimal size of a Crane–Kedlaya parameter set -/

namespace Green4OptimalModelParameter

open Green4AdjacentFamilySizes

def quadratic (k : ℕ) := 4*k^2+5*k

theorem crosses (n : ℕ) : ∃ k, 2*n ≤ quadratic k := by
  exact ⟨n, by unfold quadratic; omega⟩

def parameter (n : ℕ) : ℕ := Nat.find (crosses n)

theorem parameter_spec (n : ℕ) : 2*n ≤ quadratic (parameter n) := Nat.find_spec (crosses n)

theorem before {n k : ℕ} (h : k < parameter n) : quadratic k < 2*n :=
  lt_of_not_ge (Nat.find_min (crosses n) h)

theorem parameter_range {n : ℕ} (hn : 6 ≤ n) : 1 ≤ parameter n ∧ 2*parameter n ≤ n := by
  have h0 := parameter_spec n
  have h1 : parameter n ≠ 0 := by
    intro he
    simp [he,quadratic] at h0
    omega
  have h2 : parameter n ≤ n/2 := Nat.find_min' (crosses n) (by
    have : 3 ≤ n/2 := by omega
    have : 2*n ≤ 4*(n/2)+2 := by omega
    unfold quadratic
    nlinarith [Nat.zero_le ((n/2)^2)])
  omega

theorem unique_peak {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) (hb : 2*k ≤ n)
    (hne : k ≠ parameter n) : weight n k < weight n (parameter n) := by
  obtain ⟨hs,hf⟩ := parameter_range hn
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hm : StrictMonoOn (weight n) (Set.Icc 1 (parameter n)) := by
      apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
      intro a _ ha hsa
      change 1 ≤ a ∧ a ≤ parameter n at ha
      change 1 ≤ a+1 ∧ a+1 ≤ parameter n at hsa
      exact ((compare_next hn ha.1 (by omega)).1).2 (before (by omega))
    exact hm ⟨hk,hl.le⟩ ⟨hs,le_rfl⟩ hl
  · have hm : StrictAntiOn (weight n) (Set.Icc (parameter n) (n/2)) := by
      apply strictAntiOn_of_succ_lt Set.ordConnected_Icc
      intro a _ ha hsa
      change parameter n ≤ a ∧ a ≤ n/2 at ha
      change parameter n ≤ a+1 ∧ a+1 ≤ n/2 at hsa
      apply ((compare_next hn (by omega) (by omega)).2).2
      have hq := parameter_spec n
      exact hq.trans (by unfold quadratic; gcongr <;> exact ha.1)
    exact hm ⟨le_rfl,by omega⟩ ⟨hr.le,by omega⟩ hr

end Green4OptimalModelParameter

#print axioms Green4OptimalModelParameter.quadratic
#print axioms Green4OptimalModelParameter.crosses
#print axioms Green4OptimalModelParameter.parameter
#print axioms Green4OptimalModelParameter.parameter_spec
#print axioms Green4OptimalModelParameter.before
#print axioms Green4OptimalModelParameter.parameter_range
#print axioms Green4OptimalModelParameter.unique_peak
