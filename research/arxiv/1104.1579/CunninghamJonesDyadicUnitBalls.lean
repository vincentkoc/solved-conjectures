import CunninghamJonesTameGaloisOrders

/-! Near roots in a unit ball for a monic polynomial over the dyadic field. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem close_trans {a b c : Dyadic} (ab : ‖a-b‖<1) (bc : ‖b-c‖<1) : ‖a-c‖<1 := by
  rw [show a-c=(a-b)+(b-c) by ring]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ab bc)

theorem near_root_of_small_value (P : LocalPolynomial) (mon : P.Monic) (z : Dyadic)
    (small : ‖(P.map (algebraMap ℚ_[2] Dyadic)).eval z‖<1) :
    ∃ u∈P.rootSet Dyadic, ‖z-u‖<1 := by
  let T := P.map (algebraMap ℚ_[2] Dyadic)
  have tm : T.Monic := mon.map _
  by_contra! none
  have bound (S : Multiset Dyadic) (h : ∀ u∈S, 1≤‖z-u‖) :
      1≤‖(S.map (z-·)).prod‖ := by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons a S ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact one_le_mul_of_one_le_of_one_le (h _ (Multiset.mem_cons_self ..))
        (ih fun u hu => h _ (Multiset.mem_cons_of_mem hu))
  have le : 1≤‖T.eval z‖ := by
    rw [(IsAlgClosed.splits T).eval_eq_prod_roots_of_monic tm]
    apply bound
    intro u hu
    apply none u
    simpa only [Polynomial.rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,Polynomial.aroots] using hu
  exact (not_lt_of_ge le) small

#print axioms close_trans
#print axioms near_root_of_small_value
end
end CunninghamChain.JonesFactorCounting.TameFields
