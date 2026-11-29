import Green53CentralRadiusParameters

/-! # The linear excess above the median permitted by the pin budget -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps

theorem cap_parameters (K n s R : ℕ) (Q : ℕ) (scale : Q=hole_scale (4*K+2) (4*s+3))
    (large : 2*(4*K+3)*(Q*Q)≤n) (num : 64≤n) (rad : R≤n/2+n/Q) :
    ∃ r t D : ℕ, 2*(n/Q)+2≤r ∧ r≤D ∧ r≤n ∧ 16*(s*D)≤n ∧ K*(2*r)+t≤D ∧
      n/4+1≤n-(n/2+K*(2*r)) ∧
      4*K*(n-r).choose t < (n-R).choose t*2^t := by
  obtain ⟨m,b,pin,span,margin,count,_,degree,_⟩ := parameters (4*K+2) n (4*s+3) Q scale (by simpa using large)
  let t := Q*m
  let r := 8*t
  let D := (8*(4*K+2)+1)*t
  have hq : 0<Q := by rw [scale,hole_scale]; omega
  have big : K*(2*r)+t≤D := by dsimp [r,D]; nlinarith [Nat.zero_le (K*t)]
  have short : 16*(s*D)≤n := by change 4*((4*s+3)*D)≤n at degree; nlinarith
  have room : 8*(K*(2*r))≤n := by
    change 4*((4*s+3)*D)≤n at degree
    nlinarith [Nat.zero_le (s*D)]
  have compare := explicit_binomial_gap n R Q m 0 (4*K) hq pin (by omega) span (by omega)
  have mt : 1≤Q*m := by
    have hm : 0 < m := by omega
    exact Nat.mul_pos hq hm
  exact ⟨r,t,D,by dsimp [r,t]; omega,by dsimp [r,D]; nlinarith [Nat.zero_le (K*t)],pin,short,big,
    by omega,by simpa [r,t,Nat.mul_comm] using compare⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.cap_parameters
