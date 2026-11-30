import CunninghamJonesFactorParameterGap
import CunninghamJonesSlopeConstantBounds

/-! A factor with small constant coefficient in every reducible Jones specialization. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

def bad (t j : ℕ) : Prop := 3≤t ∧ Odd t ∧
  ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

structure FactorPair (t j : ℕ) where
  left : ℤ[X]
  right : ℤ[X]
  left_monic : left.Monic
  right_monic : right.Monic
  left_degree : 0<left.natDegree
  right_degree : 0<right.natDegree
  total_degree : (left*right).natDegree=j+1
  product_eq : left*right=augmented t j
  norm_sq : (left.coeff 0).natAbs^2≤2^t
  divides : (left.coeff 0).natAbs∣jonesConstant t
  grows : 2^(t-2)≤(left.coeff 0).natAbs^(j+1)

private theorem make_pair {t j : ℕ} (ht : 3≤t) (ot : Odd t) {A B : ℤ[X]}
    (a : A.Monic) (b : B.Monic) (ap : 0<A.natDegree) (bp : 0<B.natDegree)
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j)
    (small : (A.coeff 0).natAbs≤(B.coeff 0).natAbs) : Nonempty (FactorPair t j) := by
  let H : ℤ[X] := X-1
  have hm : H.Monic := by simpa [H] using (monic_X_sub_C (1:ℤ))
  have hd : H.natDegree=1 := by simpa [H] using (natDegree_X_sub_C (1:ℤ))
  have con := congrArg (fun f : ℤ[X] => f.coeff 0) fac
  have prod : (A.coeff 0).natAbs*(B.coeff 0).natAbs=jonesConstant t := by
    have eq : A.coeff 0*B.coeff 0=(jonesConstant t:ℤ) := by
      simpa [jonesSumPolynomial,finsetSum_coeff,coeff_X_pow] using con
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have relation := JonesDyadic.constant_relation ot
  have positive := Nat.one_lt_pow (by omega : t≠0) (by decide : 1<2)
  have low := (JonesSlope.constant_bounds ht ot a (fac ▸ dvd_mul_right ..)).1
  have total := (jonesSumPolynomial_shape (jonesConstant t) j).1
  rw [← fac,a.natDegree_mul b] at total
  refine ⟨⟨A,H*B,a,hm.mul b,ap,?_,?_,?_,?_,prod ▸ dvd_mul_right ..,?_⟩⟩
  · rw [hm.natDegree_mul b,hd];omega
  · rw [a.natDegree_mul (hm.mul b),hm.natDegree_mul b,hd];omega
  · change A*(H*B)=H*_
    rw [← fac];ring
  · rw [sq]
    exact (Nat.mul_le_mul_left _ small).trans (by omega)
  · apply le_trans _ low
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ ap)

theorem has_pair {t j : ℕ} (hj : 0<j) (h : bad t j) : Nonempty (FactorPair t j) := by
  obtain ⟨ht,ho,red⟩ := h
  by_contra no
  apply red
  obtain ⟨hd,hm⟩ := jonesSumPolynomial_shape (jonesConstant t) j
  have mon := hm hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun eq => by rw [eq,natDegree_one] at hd;omega,?_⟩
  intro A B a b fac
  by_contra! fail
  have ap : 0<A.natDegree := Nat.pos_of_ne_zero fail.1
  have bp : 0<B.natDegree := Nat.pos_of_ne_zero fail.2
  apply no
  rcases le_total (A.coeff 0).natAbs (B.coeff 0).natAbs with le|le
  · exact make_pair ht ho a b ap bp fac le
  · exact make_pair ht ho b a bp ap ((mul_comm B A).trans fac) le

#print axioms has_pair
end CunninghamChain.JonesFactorCounting
