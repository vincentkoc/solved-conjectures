import Green51QuarticCoverBudget
import Green51OddPolynomialCoverSpectrum

/-! # A uniform bound for polynomial graph families of degree at most four -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem quartic_eval (P : K[X]) (deg : P.natDegree ≤ 4) (x : K) :
    P.eval x=quartic (P.coeff 4) (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  rw [eval_eq_sum_range' (n := 5) (by omega : P.natDegree < 5)]
  simp [Finset.sum_range_succ,quartic,cubic]
  <;> ring

theorem polynomial_budget {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (P : Fin k → K[X]) (deg : ∀ i,(P i).natDegree ≤ 4)
    {B : ℕ} (lb : ∀ f : K×K,f≠0 → -(B:ℤ)≤kloosterman f) :
    (2^m-1)*2^m ≤ 2^k*((missed (fun i x => (P i).eval x)).card+k*(2^m-1)+2^m*B) := by
  classical
  have n : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
  have det := quartic_omissions (fun i => (P i).coeff 4) (fun i => (P i).coeff 3)
    (fun i => (P i).coeff 2) (fun i => (P i).coeff 1) (fun i => (P i).coeff 0)
    (odd_trace dim odd) (Int.natCast_nonneg B) lb
  have poly : (fun i x => (P i).eval x)=
      (fun i => quartic ((P i).coeff 4) ((P i).coeff 3) ((P i).coeff 2) ((P i).coeff 1) ((P i).coeff 0)) :=
    funext (fun i => funext (quartic_eval _ (deg i)))
  rw [←poly,Fintype.card_fin,Fintype.card_units,n] at det
  exact_mod_cast det

theorem elementary_budget {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (P : Fin k → K[X]) (deg : ∀ i,(P i).natDegree ≤ 4) :
    (2^m-1)*2^m ≤ 2^k*((missed (fun i x => (P i).eval x)).card+k*(2^m-1)+
      2^m*2^((3*m+3)/4+1)) := by
  apply polynomial_budget dim odd P deg
  intro f hf
  apply fourth_lower (by positivity) _ f hf
  have n : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
  rw [n]
  push_cast
  calc 3*((2:ℤ)^m)^3 ≤ (2:ℤ)^2*((2:ℤ)^m)^3 := by gcongr <;> norm_num
       _ = (2:ℤ)^(2+m*3) := by rw [pow_add,pow_mul]
       _ ≤ (2:ℤ)^(((3*m+3)/4+1)*4) := by gcongr <;> omega
       _ = _ := by rw [pow_mul]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.quartic_eval
#print axioms Green51QuarticGraphs.polynomial_budget
#print axioms Green51QuarticGraphs.elementary_budget
