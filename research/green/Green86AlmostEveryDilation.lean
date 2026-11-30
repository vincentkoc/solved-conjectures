import Green86DilationMeasureTail

/-! Almost every dilation works eventually along any prescribed sequence
of finite frequency sets, with an overlap budget allowed to vary with the set. -/

namespace Green86AlmostEveryDilation

open MeasureTheory Filter Finset Green86DilationMeasureTail Green86LacunaryDilations
  Green86DilationThresholds Green86DilationIntervalTransfer

def levels (n : ℕ) : ℕ := (Nat.log 2 n+1)*3+1

theorem summable_bound {n : ℕ} (hn : 0 < n) :
    2*n/(2:ℝ)^levels n ≤ 1/(n:ℝ)^2 := by
  have p : (0:ℝ)<n := by exact_mod_cast hn
  have h : (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have cube := pow_le_pow_left₀ p.le h 3
  rw [div_le_div_iff₀ (by positivity) (by positivity),levels,pow_succ (2:ℝ) ((Nat.log 2 n+1)*3),pow_mul]
  nlinarith only [cube]

/-- For a deterministic array with `n+1` elements in row `n`, data in
different rows may vary arbitrarily. One real parameter controls all large rows. -/
theorem eventually_all (A : ℕ → Finset ℕ) (L : ℕ → ℕ)
    (sizes : ∀ n, (A n).card=n+1) (pos : ∀ n i, i∈A n → 0 < i)
    (positive : ∀ n, 0 < L n) (rows : ∀ n, overlap (A n) (L n)) :
    ∀ᵐ θ ∂volume, θ ∈ Set.Ico (0:ℝ) 1 → ∀ᶠ n in atTop, ∀ t : ℝ,
      Green86.numInInterval (integers (A n)) θ t ≤ 2*steps (L n) (levels (n+1)) := by
  let E (n : ℕ) := exceptional (A n) (2*steps (L n) (levels (n+1)))
  have small (n : ℕ) : volume (E n) ≤ ENNReal.ofReal (1/((n+1:ℕ):ℝ)^2) := by
    have ne : (A n).Nonempty := card_pos.mp (by rw [sizes]; omega)
    have h := tail_bound (pos n) ne (positive n) (rows n) (levels (n+1))
    rw [sizes] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (summable_bound (n := n+1) (by omega)))
  have summ : Summable (fun n : ℕ => 1/((n+1:ℕ):ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective
      (show Function.Injective (fun n : ℕ => n+1) from fun _ _ h => Nat.succ.inj h)
  have all := ae_eventually_notMem (μ := volume) (s := E)
    (ne_top_of_le_ne_top summ.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum small))
  filter_upwards [all] with θ hθ
  intro inside
  filter_upwards [hθ] with n ok
  intro t
  by_contra! bad
  exact ok ⟨inside,t,bad⟩

end Green86AlmostEveryDilation

#print axioms Green86AlmostEveryDilation.levels
#print axioms Green86AlmostEveryDilation.summable_bound
#print axioms Green86AlmostEveryDilation.eventually_all
