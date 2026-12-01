import Green51JointShearOmissionDensity
import Green51FrobeniusGraphMinimum

/-! # minimum over cubic graphs with an additive perturbation of bounded rank -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions
open scoped Classical

namespace Green51CompressedCubicRows

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def values (r k R : ℕ) : Set ℕ := {n | ∃ u a b : Fin k → K, ∃ c : ℕ → Fin k → K,
  ∃ L : K →ₗ[F] (Fin k → K), ∃ z : Fin k → K, Module.finrank F L.range ≤ R ∧
    (missed (family r u a b c L z)).card=n}

noncomputable def least (r k R : ℕ) : ℕ := sInf (values K r k R)

theorem least_attained (r k R : ℕ) : ∃ u a b : Fin k → K, ∃ c : ℕ → Fin k → K,
    ∃ L : K →ₗ[F] (Fin k → K), ∃ z : Fin k → K, Module.finrank F L.range ≤ R ∧
      (missed (family r u a b c L z)).card=least K r k R := by
  apply Nat.sInf_mem (s := values K r k R)
  exact ⟨_,0,0,0,0,0,0,by rw [LinearMap.range_zero,finrank_bot]; exact Nat.zero_le _,rfl⟩

theorem least_le_unperturbed (r k R : ℕ) : least K r k R ≤ Green51ReducedTrace.minimum K (r+1) k := by
  obtain ⟨u,a,b,c,z,eq⟩ := Green51ReducedTrace.minimum_attained K (r+1) k
  apply Nat.sInf_le (s := values K r k R)
  refine ⟨u,a,b,c,0,z,by rw [LinearMap.range_zero,finrank_bot]; exact Nat.zero_le _,?_⟩
  have same : family r u a b c 0 z=Green51ReducedTrace.graphs (r+1) u a b c z := by
    funext i x
    simp [family,perturbed,Green51ReducedTrace.graphs,Green51TwistedGraphs.shear]
  rwa [same]

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.least_attained
#print axioms Green51CompressedCubicRows.least_le_unperturbed
