import Green33MixedFactorArithmetic
import Green33SquareGapFactors
import Green33PrimeSignExceptions

/-! A fixed signed deficit is sparse on a polynomial sequence whose
squared-root model has constant residual. Nonzero constants use one
prime. At resonance the two signed polynomials force opposite primes. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33PolynomialBudgets Green33AbelianDefect
open scoped Classical Topology

theorem square_model_gap_sieve (A:ℕ[X]) (ad:0<A.natDegree) (P:ℤ[X]) (less:P.natDegree<A.natDegree)
    (d H j:ℕ) (dp:0<d) (t:ℤ) (res:∀ n:ℕ,(d:ℤ)^2*(A.eval n:ℕ)-(P.eval (n:ℤ))^2=t)
    (one:∀ p>primeCutoff d j,p.Prime → Sparse (badWitness A.eval H j p d P))
    (two:∀ p>primeCutoff d j,∀ l>primeCutoff d j,p.Prime → l.Prime → p≠l →
      Sparse (badWitness A.eval H j (p*l) d P)) : Sparse (gapHit A H j) := by
  let c:ℤ:=(d:ℤ)^2*(4*(j:ℤ)-7)+4*t
  by_cases cn:c≠0
  · apply polynomial_root_sieve (gapPolynomial A j) (gap_degree A j ad) _ (max (primeCutoff d j) c.natAbs)
    intro p high pp
    have ph:primeCutoff d j<p:=(le_max_left ..).trans_lt high
    apply (one p ph pp).eventually_mono
    refine .of_forall (fun n ⟨⟨q,w,gap⟩,root⟩=>?_)
    have g:((A.eval n:ℕ):ℤ)^2+2=2*q+j:=by exact_mod_cast gap
    have hit:(p:ℤ)∣2*(q:ℤ):=by
      change (p:ℤ)∣(gapPolynomial A j).eval (n:ℤ) at root
      rwa [gap_value,show ((A.eval n:ℕ):ℤ)^2+2-j=2*q by linarith only [g]] at root
    have pd:=remove_fixed_factor pp (by decide : (2:ℤ)≠0) ((le_max_left ..).trans_lt ph) hit
    refine ⟨q,w,gap,pd,fun sign=>?_⟩
    apply large_not_dvd cn ((le_max_right ..).trans_lt high)
    exact single_sign_divides pd _ _ (factor_product _ _ _ _ _ _ (res n) gap) sign
  push Not at cn
  let U:=signedFactor A P d (-1)
  let V:=signedFactor A P d 1
  let B:=max (primeCutoff d j) (8*(d:ℤ)^2).natAbs
  have posU:0<U.natDegree:=(signed_degree A P d (-1) dp less) ▸ ad
  have posV:0<V.natDegree:=(signed_degree A P d 1 dp less) ▸ ad
  apply polynomial_root_sieve U posU _ B
  intro p ph pp
  apply polynomial_root_sieve V posV _ (max p B)
  intro l more lp
  have lh:B<l:=(le_max_right ..).trans_lt more
  have diff:p≠l:=((le_max_left ..).trans_lt more).ne
  have pg:primeCutoff d j<p:=(le_max_left ..).trans_lt ph
  have lg:primeCutoff d j<l:=(le_max_left ..).trans_lt lh
  apply (two p pg l lg pp lp diff).eventually_mono
  refine .of_forall (fun n ⟨⟨⟨q,w,gap⟩,u⟩,v⟩=>?_)
  let k:=A.eval n;let z:=P.eval (n:ℤ)
  have minus:(p:ℤ)∣(d:ℤ)*(2*k+1)-2*z:=by
    change (p:ℤ)∣(signedFactor A P d (-1)).eval (n:ℤ) at u
    simpa only [signed_value,neg_one_mul,sub_eq_add_neg,k,z] using u
  have plus:(l:ℤ)∣(d:ℤ)*(2*k+1)+2*z:=by
    change (l:ℤ)∣(signedFactor A P d 1).eval (n:ℤ) at v
    simpa only [signed_value,one_mul,k,z] using v
  have eq:((d:ℤ)*(2*k+1)-2*z)*(d*(2*k+1)+2*z)=8*(d:ℤ)^2*q:=by
    simpa only [←show c=(d:ℤ)^2*(4*(j:ℤ)-7)+4*t from rfl,cn,add_zero] using
      factor_product (d:ℤ) z t k q j (res n) gap
  have un:8*(d:ℤ)^2≠0:=by positivity
  have pd:p∣q:=remove_fixed_factor pp un ((le_max_right ..).trans_lt ph) (eq ▸ dvd_mul_of_dvd_left minus _)
  have ld:l∣q:=remove_fixed_factor lp un ((le_max_right ..).trans_lt lh) (eq ▸ dvd_mul_of_dvd_right plus _)
  exact ⟨q,w,gap,((Nat.coprime_primes pp lp).mpr diff).mul_dvd_of_dvd_of_dvd pd ld,
    mixed_sign_impossible dp pg lg pp lp gap pd ld z minus plus⟩

#print axioms square_model_gap_sieve
end Green33PolynomialRigidity
