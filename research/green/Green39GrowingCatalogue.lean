import Green39GrowingMean
import Green39UniformCatalogue

/-! # Catalogue size versus the number of sample-dependent centres -/

open Finset Real Green39GrowingMean Green39UniformCatalogue Green39CatalogueTails
open Green39IndependentSliceProbability Green39SampledHoleMeans
open scoped Classical

namespace Green39GrowingCatalogue

theorem finite_bound {G ι : Type*} [Fintype G] [AddCommGroup G] {c k : ℕ}
    (cp : 0<c) (I : Finset ι) (F : ι → Fin c → G ≃ G)
    (large : 12*(c+1)^2 ≤ k) (order : k^2 ≤ Fintype.card G) :
    chance (fun A => ∃ i ∈ I, holes (F i) A ≤ exp (-(c:ℝ)-1)*Fintype.card G/4) k ≤
      I.card*exp (-(exp (-(c:ℝ)-1)^2/(32*c^2))*k) := by
  have pos : 0<k := by nlinarith
  have kp : (0:ℝ)<k := by exact_mod_cast pos
  have cc : (0:ℝ)<c := by exact_mod_cast cp
  have pop : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  let w := exp (-(c:ℝ)-1)
  have fit : k≤Fintype.card G := (Nat.le_self_pow (by decide : 2≠0) k).trans order
  have tail := adaptive_catalogue I F fit (u:=w*Fintype.card G/2) (by dsimp [w];positivity)
    (floor:=w*Fintype.card G/4) (by
      intro i _
      have mean := (le_div_iff₀ pop).mp (growing_mean (F i) large order)
      dsimp [w]
      linarith only [mean])
  refine tail.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  exact square_exponent kp cc (by exact_mod_cast order)

#print axioms finite_bound

end Green39GrowingCatalogue
