import Mathlib.Tactic

/-! # Accounting for a prescribed family and the anchored coordinates -/

open scoped Pointwise

namespace Green51HigherCircuitCovers

def cost (k : ℕ) : ℕ := k*(4*2^k+1)+k*(k-2)

theorem residual_allowance {k w f a e : ℕ} (anchors : w≤ f+(k-2))
    (bound : k*f≤(k+1)*e+2*k*a+k*(4*2^k+1)) :
    k*w≤(k+1)*e+2*k*a+cost k := by
  have mul := Nat.mul_le_mul_left k anchors
  unfold cost
  nlinarith only [mul,bound]

theorem seeded_budget {k m w r z e h t b r₀ : ℕ}
    (vertices : w+r=m) (labels : h+z=e) (occupied : r≤ t+z)
    (seed : r₀+(k+1)*t≤ r+(k+1)*b)
    (residual : k*w≤(k+1)*h+2*k*((t+z-r)/2)+cost k) :
    k*m+r₀≤(k+1)*e+(k+1)*b+cost k := by
  have parity : 2*((t+z-r)/2)+r≤ t+z := by omega
  have pay := Nat.mul_le_mul_left k parity
  have mass := congrArg (k*·) vertices
  have capacity := congrArg ((k+1)*·) labels
  nlinarith only [seed,residual,pay,mass,capacity,occupied]

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.residual_allowance
#print axioms Green51HigherCircuitCovers.seeded_budget
