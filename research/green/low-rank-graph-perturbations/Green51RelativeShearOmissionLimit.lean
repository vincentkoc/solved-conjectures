import Green51CommonShearGraphEquivalence

/-! # sharp graph limit with unrestricted common additive part -/

open scoped Pointwise

open Finset Filter Polynomial Green51FibreBalance Green51TwistedGraphs Green51ReducedTrace
open scoped Classical Topology

namespace Green51CompressedCubicRows

noncomputable def relativeMinimum (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]
    (r k R : ℕ) : ℕ := sInf {v | ∃ P : Fin k → K[X], ∃ L : K →ₗ[F] (Fin k → K), ∃ H : K →+ K,
      (∀ i,(P i).support ⊆ exponents (r+1)) ∧ Module.finrank F L.range ≤ R ∧
      (graphMisses (fun i x => (P i).eval x+(L x) i+H x)).card=v}

theorem relative_minimum (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]
    (r k R : ℕ) : relativeMinimum K r k R=graphMinimum K r k R := by
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨P,L,H,supp,rank,eq⟩
    exact ⟨P,L,supp,rank,(common_shear_card (fun i x => (P i).eval x+(L x) i) H).symm.trans eq⟩
  · rintro ⟨P,L,supp,rank,eq⟩
    exact ⟨P,L,0,supp,rank,(common_shear_card (fun i x => (P i).eval x+(L x) i) 0).trans eq⟩

theorem relative_limit (r k : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)] [∀ n,DecidableEq (K n)] (R m : ℕ → ℕ)
    (dim : ∀ n,Module.finrank F (K n)=m n) (odd : ∀ n,Odd (m n))
    (gap : Tendsto (fun n => m n-R n*2^(r+3)) atTop atTop) :
    Tendsto (fun n => (relativeMinimum (K n) r (k+1) (R n):ℝ)/(((Fintype.card (K n):ℝ)-1)*(Fintype.card (K n):ℝ)))
      atTop (𝓝 ((1:ℝ)/2^(k+1))) := by
  simpa only [relative_minimum] using Green51CompressedCubicRows.graph_limit r k K R m dim odd gap

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.relative_minimum
#print axioms Green51CompressedCubicRows.relative_limit
