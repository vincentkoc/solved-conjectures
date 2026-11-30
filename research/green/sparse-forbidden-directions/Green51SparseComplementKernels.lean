import Green51ForbiddenDirectionCount
import Green51HigherKernelDimension

/-! # A finite subspace alternative for sparse binary sumset complements -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51Hyperplane
open scoped Classical BigOperators Pointwise
namespace Green51SparseDirections

theorem hitting_subset (n s k h r : ℕ) (hk : 0 < k) (A D : Finset (𝔽₂ n))
    (density : threshold (2 * s) < (A.dens : ℝ)) (sub : D ⊆ (A + A)ᶜ)
    (hits : ¬∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0)
    (space : (h + 1) * (n + 1 + r) ≤ (2 * h + 1) * (2 * s + 3)) :
    (r + 1 - k) ^ k ≤ D.card * h ^ k := by
  have girth := Green51GirthFrame.girth_of_density A s density
  refine power_obstruction D (2 * s + 3) k h r (by omega) hk (fun R rd odd rel => ?_) hits ?_
  · simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using girth R (rd.trans sub) odd rel
  · simpa [𝔽₂,𝔽] using space

theorem kernel_or_size (n s k h r : ℕ) (hk : 0 < k) (A : Finset (𝔽₂ n))
    (density : threshold (2 * s) < (A.dens : ℝ))
    (space : (h + 1) * (n + 1 + r) ≤ (2 * h + 1) * (2 * s + 3)) :
    (∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ f.ker,x ∈ A + A) ∨
      (r + 1 - k) ^ k ≤ (A + A)ᶜ.card * h ^ k := by
  classical
  by_cases fit : ∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ (A + A)ᶜ,f x ≠ 0
  · obtain ⟨f,h⟩ := fit
    exact Or.inl ⟨f,fun x hx => by
      by_contra absent
      exact h x (mem_compl.mpr absent) (LinearMap.mem_ker.mp hx)⟩
  · exact Or.inr (hitting_subset n s k h r hk A _ density Subset.rfl fit space)

end Green51SparseDirections

#print axioms Green51SparseDirections.hitting_subset
#print axioms Green51SparseDirections.kernel_or_size
