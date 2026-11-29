import CunninghamBalancedEndpointVerifier
import CunninghamEndpointWeights

namespace CunninghamChain.EndpointSearch
open Polynomial LargeGap

noncomputable def endpoint (l : ℤ) : ℤ[X] :=
  monomial 0 l+monomial 1 (near l)+monomial 2 (third l)

noncomputable def sparse (l : ℤ) (N : ℕ) : ℤ[X] := separated (endpoint l) N

private lemma reflect_term {i N : ℕ} (h : i≤N) (v : ℤ) :
    reflect N (monomial i v)=monomial (N-i) v := by
  simp only [←C_mul_X_pow_eq_monomial,reflect_C_mul_X_pow,revAt_le h]

lemma sparse_eq (l : ℤ) {N : ℕ} (hN : 2≤N) :
    sparse l N=monomial 0 1+monomial N (l)+
      monomial (N-1) (near l)+monomial (N-2) (third l) := by
  rw [sparse,separated,endpoint,reflect_add,reflect_add,reflect_term (Nat.zero_le _),
    reflect_term (by omega : 1≤N),reflect_term hN]
  simp [add_assoc]

lemma sparse_reflect_eq (l : ℤ) (N : ℕ) :
    reflect N (sparse l N)=monomial N 1+monomial 0 (l)+
      monomial 1 (near l)+monomial 2 (third l) := by
  rw [sparse,separated_reflect,endpoint]
  simp [←C_mul_X_pow_eq_monomial,add_assoc]

lemma sparse_degree (l : ℤ) {N : ℕ} (hN : 2≤N) : (sparse l N).natDegree≤N := by
  rw [sparse_eq l hN]
  compute_degree

lemma sparse_at_one (l : ℤ) {N : ℕ} (hN : 2≤N) : (sparse l N).eval 1=0 := by
  rw [sparse_eq l hN]
  simp [near,third,eval_monomial] <;> ring

lemma at_ends (l : ℤ) {N : ℕ} (hN : 3≤N) :
    (sparse l N).coeff 0=1 ∧ (sparse l N).coeff N=l := by
  rw [sparse_eq l (by omega)]
  simp [coeff_one,coeff_monomial,show N≠0 by omega,show N-1≠0 by omega,show N-2≠0 by omega,
    show N-1≠N by omega,show N-2≠N by omega]

/-- Below the halfway point only the three endpoint coefficients appear.
At lags zero, one and two the correlations are independent of the degree. -/
theorem sparse_correlation (l : ℤ) {N t : ℕ} (hN : 5≤N) (ht : t≤N) :
    (sparse l N*reflect N (sparse l N)).coeff t =
      if t=0 then l else if t=1 then near l else if t=2 then third l
      else if t=N-2 then lagTwo l else if t=N-1 then lagOne l else if t=N then
        (totalEnergy l : ℤ) else 0 := by
  rw [sparse_reflect_eq,sparse_eq l (by omega)]
  simp only [add_mul,mul_add,monomial_mul_monomial,coeff_add,coeff_monomial,
    Nat.zero_add,Nat.add_zero,one_mul,mul_one,
    show N-2+1=N-1 by omega,show N-2+2=N by omega,show N-1+1=N by omega,
    show N+N≠t by omega,show N-1+N≠t by omega,show N-2+N≠t by omega,
    show N+1≠t by omega,show N+2≠t by omega,show N-1+2≠t by omega,if_false,
    @eq_comm ℕ 0 t,@eq_comm ℕ 1 t,@eq_comm ℕ 2 t,@eq_comm ℕ N t,
    @eq_comm ℕ (N-1) t,@eq_comm ℕ (N-2) t]
  split_ifs <;> first | omega | (simp [lagOne,lagTwo,totalEnergy,interiorEnergy,Int.natCast_natAbs,sq_abs] <;> ring)

#print axioms sparse_correlation
end CunninghamChain.EndpointSearch
