import Green53ExceptionalShiftPins
import Green53BasisHoleScales
import Green53HammingBinomialGap

/-! # Scales for the central radius and the exponential number of witnesses -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

theorem central_parameters (K n s : ℕ) (Q : ℕ) (scale : Q=hole_scale (4*K+2) (4*s+3))
    (large : 2*(4*K+3)*(Q*Q)≤n) (num : 64≤n) :
    ∃ r t D : ℕ, r≤D ∧ r≤n ∧ 16*(s*D)≤n ∧ K*r+t≤D ∧
      n/4+1≤n-(n/2+K*r) ∧
      4*K*(n-r).choose t < (n-(n/2-1)).choose t*2^t := by
  obtain ⟨m,b,pin,span,_,count,_,degree,_⟩ := parameters (4*K+2) n (4*s+3) Q scale (by simpa using large)
  let t := Q*m
  let r := 8*t
  let D := (8*(4*K+2)+1)*t
  have hq : 0<Q := by rw [scale,hole_scale]; omega
  have big : K*r+t≤D := by dsimp [r,D]; nlinarith [Nat.zero_le (K*t)]
  have short : 16*(s*D)≤n := by change 4*((4*s+3)*D)≤n at degree; nlinarith
  have room : 8*(K*r)≤n := by
    change 4*((4*s+3)*D)≤n at degree
    nlinarith [Nat.zero_le (s*D)]
  have compare := explicit_binomial_gap n (n/2-1) Q m 0 (4*K) hq pin (by omega) span (by omega)
  exact ⟨r,t,D,by dsimp [r,D]; nlinarith [Nat.zero_le (K*t)],pin,short,big,
    by omega,by simpa [r,t,Nat.mul_comm] using compare⟩

end Green53PairedComplements

#print axioms Green53PairedComplements.central_parameters
