import Green51SparseOcticLimit

/-! # The extremal count for self-sumsets of polynomial graphs -/

open scoped Pointwise

open Finset Polynomial Green51FibreBalance Green51CubicOmissions Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def admissible (P : K[X]) : Prop :=
  P.natDegree ≤ 8 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0 ∧ P.coeff 7 = 0

noncomputable def polynomial (u a b d e z : K) : K[X] :=
  monomial 3 u + monomial 1 a + monomial 2 b + monomial 4 d + monomial 8 e + monomial 0 z

theorem polynomial_admissible (u a b d e z : K) : admissible (polynomial u a b d e z) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [polynomial,coeff_monomial,coeff_C,show n ≠ 0 by omega,show 3 ≠ n by omega,show 1 ≠ n by omega,
      show 2 ≠ n by omega,show 4 ≠ n by omega,show 8 ≠ n by omega,show 0 ≠ n by omega]
  · norm_num [polynomial,coeff_monomial]

theorem polynomial_eval (u a b d e z x : K) :
    (polynomial u a b d e z).eval x = shear u (octicPart a b d e) z x := by
  simp [polynomial,shear,octicPart,eval_monomial]; ring

theorem sparse_eval (P : K[X]) (ok : admissible P) (x : K) :
    P.eval x = shear (P.coeff 3) (octicPart (P.coeff 1) (P.coeff 2) (P.coeff 4) (P.coeff 8)) (P.coeff 0) x := by
  obtain ⟨deg,five,six,seven⟩ := ok
  rw [eval_eq_sum_range' (n := 9) (by omega : P.natDegree < 9)]
  simp [Finset.sum_range_succ,shear,octicPart,five,six,seven]
  <;> ring

noncomputable def graphMisses {I : Type*} [DecidableEq K] (f : I → K → K) : Finset (K×K) :=
  univ.filter (fun p : K×K => p.1 ≠ 0 ∧ ∀ i,p ∉ graph (f i)+graph (f i))

theorem actual_graph_count {I : Type*} [DecidableEq K] (f : I → K → K) :
    (graphMisses f).card = (missed f).card := by
  classical
  apply congrArg Finset.card
  ext p
  have mem := Finset.ext_iff.mp (graph_omissions f) p
  simp only [graphMisses,mem_filter,mem_univ,true_and] at mem ⊢
  exact mem.symm

theorem polynomial_counts [DecidableEq K] (k : ℕ) :
    counts K k = {n | ∃ P : Fin k → K[X], (∀ i,admissible (P i)) ∧
      (graphMisses (fun i => (P i).eval)).card = n} := by
  classical
  ext n
  constructor
  · rintro ⟨u,a,b,d,e,z,h⟩
    let P := fun i => polynomial (u i) (a i) (b i) (d i) (e i) (z i)
    refine ⟨P,fun i => polynomial_admissible ..,?_⟩
    have ev : (fun i x => (P i).eval x) = family u a b d e z :=
      funext fun i => funext fun x => polynomial_eval ..
    rw [actual_graph_count,ev]
    exact h
  · rintro ⟨P,ok,h⟩
    let c (j : ℕ) (i : Fin k) := (P i).coeff j
    refine ⟨c 3,c 1,c 2,c 4,c 8,c 0,?_⟩
    have ev : (fun i x => (P i).eval x) = family (c 3) (c 1) (c 2) (c 4) (c 8) (c 0) :=
      funext fun i => funext fun x => sparse_eval _ (ok i) x
    rw [actual_graph_count,ev] at h
    exact h

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.polynomial_admissible
#print axioms Green51TwistedGraphs.polynomial_eval
#print axioms Green51TwistedGraphs.sparse_eval
#print axioms Green51TwistedGraphs.actual_graph_count
#print axioms Green51TwistedGraphs.polynomial_counts
