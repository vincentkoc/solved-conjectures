import CunninghamJonesDyadicEvaluations

/-! A product bound for the resultant from simultaneous lower bounds at the limiting roots. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

noncomputable def model (j : ℕ) := (limitForm j).map (Int.castRingHom Dyadic)

theorem model_shape {j : ℕ} (hj : 0<j) : (model j).natDegree=j+1 ∧ (model j).leadingCoeff=3 := by
  have form : model j=3*X^(j+1)-X-2 := by simp [model,limitForm]
  have hd : (model j).natDegree=j+1 := by
    rw [form]
    compute_degree!
    simp [hj.ne']
  refine ⟨hd,?_⟩
  rw [leadingCoeff,hd,form]
  simp [coeff_sub,coeff_X_pow,coeff_X,hj.ne']

theorem model_root {j : ℕ} {z : Dyadic} (mem : z∈(model j).roots) : atRoot z (limitForm j)=0 := by
  have eq := isRoot_of_mem_roots mem
  simpa [Polynomial.IsRoot,model,eval_map,atRoot] using eq

private theorem root_product {e : ℕ} (S : Multiset Dyadic) (W : Dyadic[X])
    (all : ∀ z∈S, radius e≤‖W.eval z‖) : (radius e)^S.card≤‖(S.map W.eval).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have a := all z (Multiset.mem_cons_self ..)
    have b := ih (fun y hy => all y (Multiset.mem_cons_of_mem hy))
    simpa only [Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,norm_mul,
      mul_comm (‖W.eval z‖)] using mul_le_mul b a (by unfold radius;positivity) (norm_nonneg _)

theorem resultant_lower {j e n : ℕ} (hj : 0<j) (W : ℤ[X]) (degree : W.natDegree≤n)
    (all : ∀ z∈(model j).roots,radius e≤‖atRoot z W‖) :
    ¬(2:ℤ)^(e*(j+1)+1)∣(limitForm j).resultant W (j+1) n := by
  let f := Int.castRingHom Dyadic
  let A := model j
  let B := W.map f
  have roots := (IsAlgClosed.splits A).natDegree_eq_card_roots
  obtain ⟨hd,lc⟩ := model_shape hj
  change A.natDegree=_ at hd
  change A.leadingCoeff=_ at lc
  have prod := root_product (e:=e) A.roots B (fun z hz => by
    simpa [B,atRoot,eval_map,f] using all z hz)
  rw [← roots,hd] at prod
  have value : f ((limitForm j).resultant W (j+1) n)=A.leadingCoeff^n*(A.roots.map B.eval).prod := by
    rw [← resultant_map_map]
    change A.resultant B (j+1) n=_
    rw [← hd,resultant_eq_prod_eval _ _ _ (natDegree_map_le.trans degree) (IsAlgClosed.splits _)]
  intro div
  have low := norm_dvd.mpr div
  change ‖f ((limitForm j).resultant W (j+1) n)‖≤_ at low
  rw [value,norm_mul,norm_pow,lc,norm_three,one_pow,one_mul] at low
  have shrink : radius (e*(j+1)+1)<radius e^(j+1) := by
    unfold radius
    rw [pow_succ,pow_mul]
    have pos : 0<((1/2:ℝ)^e)^(j+1) := by positivity
    linarith
  exact (not_lt_of_ge (prod.trans low)) shrink

#print axioms model_shape
#print axioms resultant_lower
end CunninghamChain.JonesFactorCounting
