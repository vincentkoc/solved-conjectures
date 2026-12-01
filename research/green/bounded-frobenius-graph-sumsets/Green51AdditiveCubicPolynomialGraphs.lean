import Green51FrobeniusGraphLimit
import Green51SparseOcticPolynomials

/-! # Optimal omission density for polynomial graph sumsets over odd-degree binary fields -/

open scoped Pointwise

open Filter Finset Polynomial Green51FibreBalance Green51CubicOmissions
open scoped Classical Topology

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def polynomial (d : ℕ) (u a b : K) (c : ℕ → K) (z : K) : K[X] :=
  monomial 3 u + monomial 1 a + monomial 2 b + monomial 0 z +
    ∑ j∈range d,monomial (2^(j+2)) (c j)

theorem evaluate_family (d : ℕ) (u a b : K) (c : ℕ → K) (z x : K) :
    (polynomial d u a b c z).eval x = Green51TwistedGraphs.shear u (part d a b c) z x := by
  have power (j : ℕ) : powerMap K j x = x^(2^j) := rfl
  simp only [polynomial,eval_add,eval_finsetSum,eval_monomial,Green51TwistedGraphs.shear,part,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Green51TwistedGraphs.octicPart,power,
    pow_one,pow_zero,mul_one,zero_mul,add_zero]
  ring

def admissible (d : ℕ) (P : K[X]) : Prop :=
  ∃ u a b c z, P = polynomial d u a b c z

noncomputable def leastPolynomialOmissions (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    [DecidableEq K] (d k : ℕ) : ℕ := sInf {n | ∃ P : Fin k → K[X], (∀ i,admissible d (P i)) ∧
      (Green51TwistedGraphs.graphMisses (fun i => (P i).eval)).card = n}

theorem least_polynomial_omissions [DecidableEq K] (d k : ℕ) :
    leastPolynomialOmissions K d k = minimum K d k := by
  classical
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨P,ok,num⟩
    choose u a b c z eq using ok
    refine ⟨u,a,b,(fun j i => c i j),z,?_⟩
    have same : (fun i x => (P i).eval x) = graphs d u a b (fun j i => c i j) z := by
      funext i x
      rw [eq i,evaluate_family]
      rfl
    rwa [Green51TwistedGraphs.actual_graph_count,same] at num
  · rintro ⟨u,a,b,c,z,num⟩
    let P := fun i => polynomial d (u i) (a i) (b i) (fun j => c j i) (z i)
    refine ⟨P,fun i => ⟨u i,a i,b i,fun j => c j i,z i,rfl⟩,?_⟩
    have same : (fun i x => (P i).eval x) = graphs d u a b c z :=
      funext fun i => funext fun x => evaluate_family ..
    rwa [Green51TwistedGraphs.actual_graph_count,same]

theorem graph_limit (d r : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)]
    (m : ℕ → ℕ) (grow : Tendsto m atTop atTop) (dim : ∀ n,Module.finrank F (K n) = m n)
    (odd : ∀ n,Odd (m n)) :
    Tendsto (fun n => (leastPolynomialOmissions (K n) d (r+1):ℝ)/
      (((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ))) atTop (𝓝 ((1:ℝ)/2^(r+1))) := by
  simp only [least_polynomial_omissions]
  exact minimum_limit K d r m grow dim odd

end Green51ReducedTrace

#print axioms Green51ReducedTrace.evaluate_family
#print axioms Green51ReducedTrace.least_polynomial_omissions
#print axioms Green51ReducedTrace.graph_limit
