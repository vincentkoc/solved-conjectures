import Erdos478SharedIntervalFactors

/-! The norm of a shared denominator over all roots of the first gap is one. -/
namespace Erdos478.EndpointSpacing
open Polynomial Finset LocalSpacing
noncomputable section

theorem norm_root_product (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖=(s.map (fun z => ‖f z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem integer_factor_unit {k j : ℕ} (hk : 0<k) (hj : j∈segment 0 k) :
    ‖((translatedGap ℂ k k).roots.map (fun z => z+(j:ℂ))).prod‖=1 := by
  let f := translatedGap ℂ k k
  have hv : f.eval (-(j:ℂ)) = -1 := by
    have ev := segment_eval 0 k (-(j:ℂ))
    rw [Nat.zero_add] at ev
    have zero : (∏ i∈segment 0 k, (-(j:ℂ)+i))=0 :=
      prod_eq_zero hj (by simp)
    simpa [zero, f] using ev
  have e := congrArg (fun x : ℂ => ‖x‖)
    ((IsAlgClosed.splits f).eval_eq_prod_roots_of_monic (translated_degree ℂ k hk).monic (-(j:ℂ)))
  have eq : (fun z : ℂ => ‖z+(j:ℂ)‖) = (fun z : ℂ => ‖-(j:ℂ)-z‖) := by
    funext z
    rw [show -(j:ℂ)-z= -(z+j) by ring,norm_neg]
  rw [hv,norm_neg,norm_one,norm_root_product] at e
  change ‖(f.roots.map (fun z => z+(j:ℂ))).prod‖=1
  rw [norm_root_product,eq]
  exact e.symm

theorem segment_factor_unit {k : ℕ} (hk : 0<k) (U : Finset ℕ) (sub : U⊆segment 0 k) :
    ‖((translatedGap ℂ k k).roots.map (fun z => ∏ j∈U,(z+(j:ℂ)))).prod‖=1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert j U hj ih =>
    simp only [prod_insert hj,Multiset.prod_map_mul,norm_mul]
    rw [integer_factor_unit hk (sub (mem_insert_self ..)),ih (Subset.trans (subset_insert ..) sub),mul_one]

#print axioms integer_factor_unit
#print axioms segment_factor_unit
end
end Erdos478.EndpointSpacing
