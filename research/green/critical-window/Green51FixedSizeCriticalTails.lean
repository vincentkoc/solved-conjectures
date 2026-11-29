import Green51CardinalityTransferBounds
import Green51HereditaryMissingTails
import Green51ShiftedCriticalLimits

/-! # The critical Poisson tails for the uniform cardinality model -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

noncomputable def inclusionRate (k : ℕ → ℕ) (n : ℕ) := (k n:ℝ)/(volume n:ℝ)

theorem mean_size (k : ℕ → ℕ) (n : ℕ) : (volume n:ℝ)*inclusionRate k n=(k n:ℝ) := by
  have pos : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold inclusionRate
  field_simp

theorem fixed_tail_limit (k : ℕ → ℕ) {t : ℝ}
    (center : Tendsto (fun n => (k n:ℝ)^2/(2*(volume n:ℝ))-Real.log (volume n)) atTop (𝓝 t))
    (b : ℕ) : Tendsto (fun n => density (tailRows (Half n) b) (k n))
      atTop (𝓝 (poissonTail (Real.exp (-t)) b)) := by
  let p := inclusionRate k
  have pos : ∀ᶠ n in atTop, 0≤p n := Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have scaled : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t) := by
    apply center.congr
    intro n
    have hp : 0<(volume n:ℝ) := by exact_mod_cast Fintype.card_pos
    dsimp [p,inclusionRate]
    field_simp <;> ring
  have high := shifted_critical p pos scaled 1
  have low := shifted_critical p pos scaled (-1)
  have htail := critical_tail _ (high.1.mono fun _ h => h.1) high.2.1 b
  have ltail := critical_tail _ (low.1.mono fun _ h => h.1) low.2.1 b
  have down := htail.sub high.2.2
  have up := ltail.add low.2.2
  rw [sub_zero] at down
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' down up
  · filter_upwards [high.1] with n bound
    have a := upper_mixture (tailRows (Half n) b) (hereditary_density _ (tail_down b))
      (k n) bound.1 bound.2 (width_pos n) (by
        change (k n:ℝ)+width n ≤ (volume n:ℝ)*shifted p 1 n
        rw [(shifted_identities p 1 n).1,show (volume n:ℝ)*p n=(k n:ℝ) from mean_size k n,one_mul])
    linarith
  · filter_upwards [low.1] with n bound
    apply lower_mixture (tailRows (Half n) b) (hereditary_density _ (tail_down b)) (k n) bound.1 bound.2 (width_pos n)
    change (volume n:ℝ)*shifted p (-1) n+width n ≤ (k n:ℝ)
    rw [(shifted_identities p (-1) n).1,show (volume n:ℝ)*p n=(k n:ℝ) from mean_size k n]
    linarith
end Green51PoissonRows

#print axioms Green51PoissonRows.inclusionRate
#print axioms Green51PoissonRows.mean_size
#print axioms Green51PoissonRows.fixed_tail_limit
