import FormalConjectures.Wikipedia.Taxicab

/-! Pair sums and cofactors of primitive fifth-power representations. -/
namespace Taxicab.FifthPowerFactors

theorem original_type : (type_of% @Taxicab.taxicab_for_5_2_2) ↔
    ∃ x : ℕ, IsTaxicabFor 5 2 2 x := Iff.rfl

def cofactor (a b : ℕ) := (a^5+b^5)/(a+b)

theorem factor_form (a t : ℕ) (h : 0<a+t) :
    cofactor a (a+t)=a^4+2*a^3*t+4*a^2*t^2+3*a*t^3+t^4 := by
  have eq : a^5+(a+t)^5=(a^4+2*a^3*t+4*a^2*t^2+3*a*t^3+t^4)*(a+(a+t)) := by ring
  unfold cofactor
  rw [eq,Nat.mul_div_cancel _ (by omega)]

theorem product_cofactor (a b : ℕ) : (a+b)*cofactor a b = a^5+b^5 := by
  wlog h : a ≤ b generalizing a b
  · have eq := this b a (by omega)
    simpa only [cofactor,add_comm b a,add_comm (b^5) (a^5)] using eq
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases zero : a+t=0
  · obtain ⟨rfl,rfl⟩ : a=0 ∧ t=0 := by omega
    decide
  rw [factor_form _ _ (by omega)]
  ring

theorem convex_bound (a b : ℕ) : (a+b)^5 ≤ 16*(a^5+b^5) := by
  wlog h : a ≤ b generalizing a b
  · simpa [add_comm b a,add_comm (b^5) (a^5)] using this b a (by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

/-- The pair sums in any positive fiber lie in an interval of multiplicative width less than two. -/
theorem pair_sum_lt_twice {a b u v : ℕ} (hpos : 0<u+v) (h : a^5+b^5=u^5+v^5) :
    a+b < 2*(u+v) := by
  have lo := convex_bound a b
  have hi : u^5+v^5 ≤ (u+v)^5 := by ring_nf; omega
  have g : (a+b)^5 < (2*(u+v))^5 := by
    rw [mul_pow]; norm_num
    have pos : 0<(u+v)^5 := by positivity
    omega
  exact lt_of_not_ge fun no => g.not_ge (Nat.pow_le_pow_left no 5)

private theorem separated (a t w : ℕ) :
    (a+t+1)^5+(a+t+1+w)^5 < a^5+(a+2*(t+1)+w)^5 := by
  ring_nf
  omega

theorem unique_at_sum {a b u v : ℕ} (sorted : a ≤ b) (sorted' : u ≤ v)
    (hs : a+b=u+v) (hv : a^5+b^5=u^5+v^5) : a=u ∧ b=v := by
  have impossible (x y z q : ℕ) (lt : x<z) (ord : z≤q)
      (s : x+y=z+q) (h : x^5+y^5=z^5+q^5) : False := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show x+1≤z by omega)
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le ord
    have zform : z=x+t+1 := by omega
    have yform : y=x+2*(t+1)+w := by omega
    have diff := separated x t w
    rw [← zform,← yform,← hw] at diff
    omega
  rcases lt_trichotomy a u with lt | eq | gt
  · exact False.elim (impossible a b u v lt sorted' hs hv)
  · omega
  · exact False.elim (impossible u v a b gt sorted hs.symm hv.symm)

#print axioms Taxicab.FifthPowerFactors.original_type
#print axioms Taxicab.FifthPowerFactors.factor_form
#print axioms Taxicab.FifthPowerFactors.product_cofactor
#print axioms Taxicab.FifthPowerFactors.convex_bound
#print axioms Taxicab.FifthPowerFactors.pair_sum_lt_twice
#print axioms Taxicab.FifthPowerFactors.unique_at_sum
end Taxicab.FifthPowerFactors
