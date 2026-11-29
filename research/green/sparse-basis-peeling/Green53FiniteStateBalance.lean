import Green53FairLayerCounts

/-! # Simultaneous bounded readings over any number of causal layers -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J] {m : ℕ}

/-- Number of integral score types times the per-type coordinate bound. -/
def stateRadius (m D : ℕ) : ℕ :=
  let H := signed_bound m D
  H*(2*H+1)^m

theorem finite_readings (S : E → Finset J) (v : E → J) (col : J → ℕ) (ord : oriented S v col)
    (w : Fin m → E → ℤ) (D L : ℕ) (range_ok : ∀ j, col j < L)
    (load : ∀ i j, ∑ e∈fiber v j, |w i e| ≤ (D:ℤ)) :
    2^Fintype.card J ≤ (2*signDen m D (Fintype.card J))^L*
      (univ.filter fun x : J → F => ∀ i, |(reading S w x i:ℝ)| ≤ (stateRadius m D:ℝ)).card := by
  classical
  let a := coeff S v w
  let H := signed_bound m D
  have counts := fair_count col a H _ (coeff_earlier S v col ord w)
    (fixed_fraction col a D (coeff_bounded S v w D load)) L
  apply counts.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have h := state_bound H (cumulative col a x L) (mem_filter.mp hx).2 i
  have cv : (cumulative col a x L i : ℝ) = (reading S w x i : ℝ) := by
    rw [←sum_layers S v col ord w L range_ok x i]
    simp only [cumulative,Finset.sum_apply,Int.cast_sum,stage_cast,a]
  rw [←cv]
  exact_mod_cast h
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.stateRadius
#print axioms Green53FiniteSigningTypes.finite_readings
