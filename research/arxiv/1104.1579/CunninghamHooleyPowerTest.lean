import CunninghamHooleyResidualFactors

/-! Convert divisibility of the residual index into the precise exponent test
used in the three ranges of Hooley's argument. -/
namespace CunninghamChain.SeriesDeficit

theorem pow_test_of_residual_dvd {p q : ℕ} (pr : p.Prime) (odd : 2<p)
    (qp : q.Prime) (dv : q∣residual p) :
    q∣p-1 ∧ (2:ZMod p)^((p-1)/q)=1 := by
  obtain ⟨j,hj⟩ := dv
  have exp : p-1=orderOf (2:ZMod p)*j*q := by
    rw [←order_mul_residual pr odd,hj];ring
  refine ⟨exp ▸ dvd_mul_left ..,?_⟩
  rw [exp,Nat.mul_div_cancel _ qp.pos,pow_mul,pow_orderOf_eq_one,one_pow]

#print axioms pow_test_of_residual_dvd
end CunninghamChain.SeriesDeficit
