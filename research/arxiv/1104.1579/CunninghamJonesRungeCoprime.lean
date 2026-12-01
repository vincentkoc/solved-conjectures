import CunninghamJonesRungeTraceHalves

/-! An odd resultant after separating the real root of unity from the geometric sum. -/
open Polynomial Finset
namespace CunninghamChain.JonesRunge

noncomputable def evenSum : ℕ → ℤ[X]
  | 0 => 1
  | k+1 => X^2*evenSum k+1

theorem evenSum_top (k : ℕ) : (evenSum k).Monic ∧ (evenSum k).natDegree=2*k := by
  induction k with
  | zero => simp [evenSum]
  | succ k ih =>
    have hm : (X^2*evenSum k).Monic := (monic_X.pow 2).mul ih.1
    have hd : (X^2*evenSum k).natDegree=2+2*k := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ih.1.ne_zero,natDegree_X_pow,ih.2]
    have lt : (1:ℤ[X]).natDegree < (X^2*evenSum k).natDegree := by rw [natDegree_one,hd];omega
    change (X^2*evenSum k+1).Monic ∧ (X^2*evenSum k+1).natDegree=2*(k+1)
    constructor
    · exact (leadingCoeff_add_of_degree_lt' (degree_lt_degree lt)).trans hm.leadingCoeff
    · rw [natDegree_add_eq_left_of_natDegree_lt lt,hd];omega

theorem evenSum_at_one (k : ℕ) : (evenSum k).eval 1 = k+1 := by
  induction k with
  | zero => simp [evenSum]
  | succ k ih => simp [evenSum,ih,Nat.cast_succ]

theorem paired_sum (k : ℕ) : ∑ i ∈ range (2*(k+1)), (X:ℤ[X])^i = (X+1)*evenSum k := by
  induction k with
  | zero => norm_num [evenSum,sum_range_succ,add_comm]
  | succ k ih =>
    rw [show 2*(k+1+1)=2*(k+1)+1+1 by omega,geom_sum_succ,geom_sum_succ,ih,evenSum]
    ring

theorem odd_resultant (k : ℕ) :
    (evenSum k).resultant (half k) (evenSum k).natDegree ((half k).natDegree+1) ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  let P := (evenSum k).map f
  let m := (evenSum k).natDegree
  let n := (half k).natDegree
  have mon := (evenSum_top k).1
  have md : P.natDegree=m := mon.natDegree_map f
  have top : P.coeff m=1 := md ▸ (mon.map f).coeff_natDegree
  have ep : P.eval 1=(k:ZMod 2)+1 := by
    have h:=congrArg f (evenSum_at_one k)
    simpa only [P,←eval_map_apply, map_one,map_add,map_natCast] using h
  intro e
  have he := congrArg f e
  change f ((evenSum k).resultant (half k) m (n+1))=0 at he
  rw [←resultant_map_map,half_mod_two] at he
  change P.resultant (1+C ((k:ZMod 2)+1)*X) m (n+1)=0 at he
  rcases (show ∀ c : ZMod 2, c=0 ∨ c=1 by decide) ((k:ZMod 2)+1) with hc|hc
  · rw [hc,C_0,zero_mul,add_zero,resultant_one_right,top,one_pow] at he
    exact one_ne_zero he
  · rw [hc,C_1,one_mul,add_comm,show n+1=1+n by omega] at he
    rw [resultant_add_right_deg _ _ _ _ _ (show (X+1:(ZMod 2)[X]).natDegree ≤ 1 by
          simpa only [C_1] using (natDegree_X_add_C (1:ZMod 2)).le),
        top,one_pow,one_mul] at he
    change P.resultant (X+C (1:ZMod 2)) m 1=0 at he
    rw [resultant_X_add_C_right _ _ _ md.le,
        show -(1:ZMod 2)=1 by decide,ep,hc,one_pow,one_mul] at he
    exact one_ne_zero he

noncomputable def obstruction (k : ℕ) : ℤ :=
  ((X+1)*evenSum k).resultant (half k) (1+(evenSum k).natDegree) ((half k).natDegree+1)

theorem obstruction_ne_zero {k : ℕ} (hk : 1 ≤ k) : obstruction k≠0 := by
  have dl : (X+(1:ℤ[X])).natDegree=1 := natDegree_X_add_C 1
  have h:=resultant_mul_left (X+(1:ℤ[X])) (evenSum k) (half k) ((half k).natDegree+1) (by omega)
  rw [dl] at h
  unfold obstruction
  rw [h]
  change (X+C (1:ℤ)).resultant (half k) 1 _ * _ ≠ 0
  rw [resultant_X_add_C_left _ _ _ (by omega)]
  exact mul_ne_zero (half_at_neg_one hk) (odd_resultant k)

#print axioms obstruction_ne_zero
end CunninghamChain.JonesRunge
