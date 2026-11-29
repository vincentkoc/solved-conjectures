import Green53GrowingBallScales
import Green53LogarithmicSamplingGain

/-! # A square-root range for the number of central-ball conditions -/

open scoped Pointwise

open Green53BasisHoles Green53GrowingBasisCovers
namespace Green53GrowingShiftPairs

def shift_threshold (K : ℕ) := 2*((K+1).log2+12)*(growing_scale (1024*(K+1)))^2

theorem shift_parameters (K n : ℕ) (large : shift_threshold K≤n) :
    ∃ M r t u : ℕ, 0<M ∧ 256≤n ∧ 128*((K+1)*M)≤n ∧ 64*(K*(n/M+1))≤n ∧ 128*u≤n ∧
      1024*((K+1)*t)≤n ∧ M*r≤u ∧ n/4+1 ≤ n-(n/2+K*(n/M+1)+u) ∧
      4*K*(n-r).choose t < (n-(n/2-1)).choose t*2^t := by
  let A := 1024*(K+1)
  let M := 256*(K+1)
  let Q := growing_scale A
  let L := (K+1).log2+11
  have logsize : A<2^L := by
    have h : K+1<2^((K+1).log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
    have z := Nat.mul_lt_mul_of_pos_left h (by decide : 0<2^10)
    dsimp [L,A]
    rw [show (K+1).log2+11=10+((K+1).log2+1) by omega,pow_add]
    exact z
  have size : 2*(L+1)*(Q*Q)≤n := by simpa only [A,L,Q,sq,Nat.add_assoc,shift_threshold] using large
  obtain ⟨m,b,pin,span,_,budget,_,_,short,_⟩ := growing_parameters A n L Q rfl logsize size
  let t := Q*m
  let u := n/128
  have q : M≤Q := by dsimp [M,Q,growing_scale,A]; omega
  have pos : 0<M := by dsimp [M]; positivity
  have qq : Q*Q≤n := by nlinarith [Nat.zero_le (L*(Q*Q))]
  have ms := (Nat.mul_le_mul q q).trans qq
  have low : 128*(K+1)≤M := by dsimp [M]; omega
  have choices : 128*((K+1)*M)≤n := by
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right M low).trans ms
  have big : 128*K+256≤n := by dsimp [M] at ms; nlinarith [Nat.zero_le (K*K)]
  have per := (Nat.mul_le_mul_right (n/M) (show 128*K≤M by dsimp [M]; omega)).trans
    (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n M : M*(n/M)≤n)
  have bins : 64*(K*(n/M+1))≤n := by nlinarith
  have rare : 128*u≤n := by dsimp [u]; omega
  change 16*(16*(A+1)*t)≤n at short
  have dense : M*(8*t)≤u := (Nat.le_div_iff_mul_le (by decide)).mpr (by dsimp [M,A] at *; nlinarith)
  have sam : 1024*((K+1)*t)≤n := by dsimp [A] at short; nlinarith [Nat.zero_le (K*t)]
  have four : 4*K<2^m := by
    have h := Nat.mul_le_mul_left A (Nat.one_le_pow b 2 (by decide))
    dsimp [A] at h budget
    nlinarith
  have qpos : 0<Q := pos.trans_le q
  have gain := log_budget_gap n (n/2-1) Q m 0 (4*K) qpos pin (by omega) span (by simpa using four)
  have hn : 256≤n := (Nat.le_add_left _ _).trans big
  have space (a c d : ℕ) (ha : 64*a≤d) (hc : 128*c≤d) (hd : 256≤d) : d/4+1 ≤ d-(d/2+a+c) := by omega
  exact ⟨M,8*t,t,u,pos,hn,choices,bins,rare,sam,dense,space _ _ _ bins rare hn,by simpa [t,Nat.mul_comm] using gain⟩

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.shift_threshold
#print axioms Green53GrowingShiftPairs.shift_parameters
