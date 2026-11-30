import Green51TransitiveMeanContraction
import Green51CardinalMarkedSlices

/-! # Relative concentration for the full count under independent draws -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

theorem full_variance (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    (∑ a : Fin k → Cube (n+r),((tally r (univ.image a):ℝ)/fullMean n r k-1)^2)≤ pop n r k*excess n r k := by
  apply centered_contraction (G:=Motion (n+r)) (fun a : Fin k → Cube (n+r) => (tally r (univ.image a):ℝ)/fullMean n r k)
    (fun g a => graphCount ((tupleMotion k g).symm a)/graphMean n r k) 1 _ (full_relative_mean hr)
  intro g
  have id := Equiv.sum_comp (tupleMotion k g).symm
    (fun a : Fin k → Cube (n+r) => (graphCount a/graphMean n r k-1)^2)
  exact id.le.trans (graph_relative n k hr large)

def inaccurate {d : ℕ} (n r k : ℕ) (ε : ℝ) (D : Finset (Cube d)) :=
  ε≤|(tally r D:ℝ)/fullMean n r k-1|

theorem relative_tail (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) {ε : ℝ} (ep : 0<ε) :
    trialProb (n+r) k (inaccurate n r k ε)≤ excess n r k/ε^2 := by
  let Z := fun a : Fin k → Cube (n+r) => (tally r (univ.image a):ℝ)/fullMean n r k-1
  let B := univ.filter fun a : Fin k → Cube (n+r) => inaccurate n r k ε (univ.image a)
  have each : ∑ a : Fin k → Cube (n+r),(if inaccurate n r k ε (univ.image a) then ε^2 else 0)≤∑ a : Fin k → Cube (n+r),(Z a)^2 := by
    apply sum_le_sum
    intro a _
    by_cases h : inaccurate n r k ε (univ.image a)
    · rw [if_pos h]
      simpa only [sq_abs] using pow_le_pow_left₀ ep.le (show ε≤|Z a| from h) 2
    · rw [if_neg h];exact sq_nonneg _
  rw [←sum_filter,sum_const,nsmul_eq_mul] at each
  change (B.card:ℝ)*ε^2≤_ at each
  change (B.card:ℝ)/pop n r k≤_
  apply (div_le_div_iff₀ (by unfold pop;positivity) (sq_pos_of_pos ep)).mpr
  exact (each.trans (full_variance n k hr large)).trans_eq (mul_comm ..)

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.full_variance
#print axioms Green51AffineCountConcentration.relative_tail
