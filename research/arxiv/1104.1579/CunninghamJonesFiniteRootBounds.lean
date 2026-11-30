import CunninghamJonesLocalPrimaryReduction
import CunninghamJonesFiniteWildResidues

/-! Roots of each divisor of the finite Jones polynomial lie in the dyadic unit ball. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem finite_monic {m j : ℕ} (jp : 0<j) : (finiteModel m j).Monic :=
  ((jonesSumPolynomial_shape m j).2 jp).map _

theorem finite_root_norm_le {m j : ℕ} (jp : 0<j) {z : Dyadic}
    (root : ((finiteModel m j).map closureMap).IsRoot z) : ‖z‖≤1 := by
  by_contra! gt
  have eq : (finiteModel m j).map closureMap=(jonesSumPolynomial m j).map (Int.castRingHom Dyadic) := by
    rw [finiteModel,map_map]
    congr 1
  rw [eq] at root
  change Polynomial.eval z _=0 at root
  have p := congrArg (Polynomial.eval z) (jones_geometric_map (Int.castRingHom Dyadic) m j)
  simp only [eval_mul,eval_sub,eval_add,eval_pow,eval_X,eval_one,eval_natCast,map_natCast,root,mul_zero] at p
  have form : z^(j+1)=(m:Dyadic)+(1-m)*z := by linear_combination -p
  have msmall := IsUltrametricDist.norm_natCast_le_one Dyadic m
  have diff : ‖(1:Dyadic)-m‖≤1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by simpa using msmall))
  have high : ‖z^(j+1)‖≤‖z‖ := by
    rw [form]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (msmall.trans gt.le)
      (by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) diff))
  rw [norm_pow,pow_succ] at high
  exact (not_lt_of_ge high) (lt_mul_of_one_lt_left (zero_lt_one.trans gt) (one_lt_pow₀ gt jp.ne'))

theorem finite_divisor_bounded {m j : ℕ} (jp : 0<j) {A : DyadicPolynomial}
    (ad : A∣finiteModel m j) : ∀ z∈(A.map closureMap).roots,‖z‖≤1 := by
  intro z hz
  apply finite_root_norm_le jp (m:=m)
  apply isRoot_of_mem_roots
  exact Multiset.mem_of_le (roots.le_of_dvd ((finite_monic jp).map closureMap).ne_zero
    (Polynomial.map_dvd closureMap ad)) hz

#print axioms finite_divisor_bounded
end
end CunninghamChain.JonesFactorCounting
