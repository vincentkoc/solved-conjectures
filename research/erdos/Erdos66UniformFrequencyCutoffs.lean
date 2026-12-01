import Erdos66HardCutoffProfile

/-! Uniform hard-cutoff cancellation over all frequencies separated from one. -/

open Filter Real AdditiveCombinatorics Erdos66IntervalMomentInversion Erdos66UniformDiscLaw
open scoped Topology

namespace Erdos66UniformFrequencyCutoffs

theorem uniform {A : Set ℕ} {c : ℝ}
    (law : Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (𝓝 c))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ w : ℂ, ‖w‖ = 1 → (B : ℝ) ≤ n * ‖1 - w‖ →
      ‖hard A n w / (sqrt (scale n) : ℝ)‖ < ε := by
  classical
  by_contra! bad
  choose m mge w unit sep large using bad
  let b : ℕ → ℕ := Nat.rec 0 (fun _ j => m j + 1)
  have suc (k : ℕ) : b (k+1) = m (b k) + 1 := rfl
  have inc : StrictMono b := strictMono_nat_of_lt_succ (fun k => by
    rw [suc]; exact Nat.lt_succ_of_le (mge _))
  let n := fun k => m (b k)
  have ninc : StrictMono n := strictMono_nat_of_lt_succ (fun k => by
    have h := mge (b (k+1))
    rw [suc] at h
    exact h)
  let W (N : ℕ) : ℂ := if h : ∃ k, n k = N then w (b h.choose) else -1
  have atIndex (k : ℕ) : W (n k) = w (b k) := by
    have h : ∃ j, n j = n k := ⟨k, rfl⟩
    simp only [W, dif_pos h, ninc.injective h.choose_spec]
  have units (N : ℕ) : ‖W N‖ = 1 := by
    unfold W
    split
    · apply unit
    · simp
  have far : Tendsto (fun N : ℕ => (N : ℝ) * ‖1 - W N‖) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    obtain ⟨K, ht⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop (n K)] with N hN
    by_cases h : ∃ k, n k = N
    · obtain ⟨k, rfl⟩ := h
      rw [atIndex]
      have hk : K ≤ k := ninc.le_iff_le.mp hN
      have hkb : K ≤ b k := hk.trans (inc.id_le k)
      exact (ht.trans (by exact_mod_cast hkb)).trans (sep (b k))
    · simp only [W, dif_neg h]
      have hKN : K ≤ N := (ninc.id_le K).trans hN
      have hr : (K : ℝ) ≤ N := by exact_mod_cast hKN
      norm_num
      linarith
  have tends := (Erdos66HardCutoffProfile.cancellation law units far).comp ninc.tendsto_atTop
  have ev := Metric.tendsto_nhds.mp tends ε ep
  obtain ⟨k, hk⟩ := ev.exists
  change dist (hard A (n k) (W (n k)) / (sqrt (scale (n k)) : ℝ)) 0 < ε at hk
  rw [dist_zero_right, atIndex] at hk
  exact (not_lt_of_ge (large (b k))) hk

end Erdos66UniformFrequencyCutoffs
