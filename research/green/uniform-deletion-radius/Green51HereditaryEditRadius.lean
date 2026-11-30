import Green51DeletionSecantIdentity
import Green51ExponentialSecantMismatch

/-! # The exact radius of uniform first-order sumset loss under deletions -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem original (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam : ℝ} (pos : 0<lam)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam)) :
    (∀ ε : ℝ, 0<ε → Tendsto (fun i => ((deletion_failures (d i) (s i) (H i) lam ε).card:ℝ)/
      ((2^(d i)).choose (s i):ℝ)) atTop (𝓝 0)) ↔ Tendsto (fun i => (H i:ℝ)/s i) atTop (𝓝 0) := by
  constructor
  · intro law
    apply tendsto_order.mpr
    constructor
    · intro x neg
      exact Eventually.of_forall fun i => neg.trans_le (by positivity)
    · intro θ tp
      by_contra allbad
      have often : ∃ᶠ i in atTop,θ≤(H i:ℝ)/s i := by
        simpa only [not_lt] using not_eventually.mp allbad
      obtain ⟨ρ,rp,rs,rt,unequal⟩ := nontangent pos tp
      exact unequal (secant_identity d s H gd gs pos rp rs rt mass often law)
  · intro width ε ep
    exact sublinear d s H gd gs pos mass width ep

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.original
