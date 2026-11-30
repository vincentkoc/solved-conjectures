import Erdos478SeparatedReciprocalRoots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.Splits

/-! Resultant tests with the integral degrees retained after reduction. -/
namespace Erdos478.ProjectiveErasures
open Polynomial
noncomputable section

theorem coprime_of_no_common_split_root {K : Type*} [Field K] (f g : K[X])
    (nz : f≠0) (split : f.Splits) (avoid : ∀ t : K, f.eval t=0 → g.eval t≠0) :
    IsCoprime f g := by
  apply isCoprime_of_dvd _ _ (fun h => nz h.1)
  intro h hu hn df dg
  obtain ⟨t,rt⟩ := (split.of_dvd nz df).exists_eval_eq_zero
    (ne_of_gt (degree_pos_of_ne_zero_of_nonunit hn hu))
  obtain ⟨u,ru⟩ := df
  obtain ⟨v,rv⟩ := dg
  exact avoid t (by simp [ru,rt]) (by simp [rv,rt])

theorem resultant_reduction_of_common_root {R F : Type*} [CommRing R] [CommRing F]
    (φ : R →+* F) (f g : R[X]) (space : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (t : F) (left : (f.map φ).eval t=0) (right : (g.map φ).eval t=0) :
    φ (f.resultant g) = 0 := by
  obtain ⟨u,v,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl space
  have test := congrArg (fun p : R[X] => (p.map φ).eval t) eq
  simpa only [Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,eval_C,
    left,right,zero_mul,add_zero] using test.symm

#print axioms coprime_of_no_common_split_root
#print axioms resultant_reduction_of_common_root
end
end Erdos478.ProjectiveErasures
