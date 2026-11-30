import Green51DegreeBoundedProjectionBasis
import Green51ForbiddenDirectionCount

/-! # A lower bound on the evaluation rank of a binary kernel obstruction -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51SparseDirections
open scoped BigOperators Classical
namespace Green51PolynomialWitnesses

private theorem preserves_hit {n k : ℕ} (D B : Finset (𝔽₂ n))
    (images : ∀ f : (𝔽₂ n) →ₗ[F] (Fin k → F),B.image f = D.image f)
    (no : ¬∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0) :
    ¬∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ B,f x ≠ 0 := by
  rintro ⟨f,safe⟩
  apply no
  refine ⟨f,fun x xd zero => ?_⟩
  have hit : 0 ∈ D.image f := mem_image.mpr ⟨x,xd,zero⟩
  rw [←images f] at hit
  obtain ⟨b,bb,eq⟩ := mem_image.mp hit
  exact safe b bb eq

theorem rank_count {n : ℕ} (D : Finset (𝔽₂ n)) (g k h r : ℕ) (hg : 0 < g) (hk : 0 < k)
    (girth : ∀ R ⊆ D, Odd R.card → (∑ a ∈ R,a) = 0 → g ≤ R.card)
    (no : ¬∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0)
    (space : (h + 1) * (n + 1 + r) ≤ (2 * h + 1) * g) :
    r.choose k ≤ evaluationRank k D * h.choose k := by
  obtain ⟨B,bd,size,images⟩ := same_images k D
  apply (rank_obstruction B g k h r hg hk (fun R rb => girth R (rb.trans bd)) (preserves_hit D B images no)
    (by simpa [𝔽₂,𝔽] using space)).trans
  exact Nat.mul_le_mul_right _ size

theorem rank_power {n : ℕ} (D : Finset (𝔽₂ n)) (g k h r : ℕ) (hg : 0 < g) (hk : 0 < k)
    (girth : ∀ R ⊆ D,Odd R.card → (∑ a ∈ R,a) = 0 → g ≤ R.card)
    (no : ¬∃ f : (𝔽₂ n) →ₗ[F] (Fin k → F),∀ x ∈ D,f x ≠ 0)
    (space : (h + 1) * (n + 1 + r) ≤ (2 * h + 1) * g) :
    (r + 1 - k) ^ k ≤ evaluationRank k D * h ^ k := by
  obtain ⟨B,bd,size,images⟩ := same_images k D
  apply (power_obstruction B g k h r hg hk (fun R rb => girth R (rb.trans bd)) (preserves_hit D B images no)
    (by simpa [𝔽₂,𝔽] using space)).trans
  exact Nat.mul_le_mul_right _ size

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.rank_count
#print axioms Green51PolynomialWitnesses.rank_power
