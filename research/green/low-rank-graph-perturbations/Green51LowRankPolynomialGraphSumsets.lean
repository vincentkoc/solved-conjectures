import Green51AdditivePerturbationLimit
import Green51BoundedFrobeniusSupport

/-! # literal polynomial graph sums with a joint low-rank additive error -/

open scoped Pointwise

open Filter Finset Polynomial Green51FibreBalance Green51CubicOmissions Green51ReducedTrace Green51TwistedGraphs
open scoped Classical Topology

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem evaluate_family {I : Type*} (r : ℕ) (u a b : I → K) (c : ℕ → I → K)
    (L : K →ₗ[F] (I → K)) (z : I → K) (i : I) (x : K) :
    (polynomial (r+1) (u i) (a i) (b i) (fun j => c j i) (z i)).eval x+(L x) i =
      family r u a b c L z i x := by
  rw [Green51ReducedTrace.evaluate_family]
  simp [family,perturbed,shear]
  abel

noncomputable def graphMinimum (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]
    (r k R : ℕ) : ℕ := sInf {v | ∃ P : Fin k → K[X], ∃ L : K →ₗ[F] (Fin k → K),
      (∀ i,(P i).support ⊆ exponents (r+1)) ∧ Module.finrank F L.range ≤ R ∧
      (graphMisses (fun i x => (P i).eval x+(L x) i)).card=v}

theorem graph_minimum [DecidableEq K] (r k R : ℕ) : graphMinimum K r k R=least K r k R := by
  classical
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨P,L,supp,rank,val⟩
    have ok (i : Fin k) : admissible (r+1) (P i) := (admissible_iff_support (r+1) (P i)).mpr (supp i)
    choose u a b c z eq using ok
    refine ⟨u,a,b,(fun j i => c i j),L,z,rank,?_⟩
    have same : (fun i x => (P i).eval x+(L x) i)=family r u a b (fun j i => c i j) L z := by
      funext i x
      rw [eq i]
      exact Green51CompressedCubicRows.evaluate_family r u a b (fun j i => c i j) L z i x
    rwa [actual_graph_count,same] at val
  · rintro ⟨u,a,b,c,L,z,rank,val⟩
    let P := fun i => polynomial (r+1) (u i) (a i) (b i) (fun j => c j i) (z i)
    refine ⟨P,L,fun i => (admissible_iff_support (r+1) (P i)).mp ⟨u i,a i,b i,(fun j => c j i),z i,rfl⟩,rank,?_⟩
    have same : (fun i x => (P i).eval x+(L x) i)=family r u a b c L z := by
      funext i x
      exact Green51CompressedCubicRows.evaluate_family r u a b c L z i x
    rwa [actual_graph_count,same]

theorem graph_limit (r k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)] (R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (odd : ∀ n,Odd (m n))
    (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop) :
    Tendsto (fun n => (graphMinimum (K n) r (k+1) (R n):ℝ)/(((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ)))
      atTop (𝓝 ((1:ℝ)/2^(k+1))) := by
  simpa only [graph_minimum] using least_limit K r k R m dim odd gap

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.evaluate_family
#print axioms Green51CompressedCubicRows.graph_minimum
#print axioms Green51CompressedCubicRows.graph_limit
