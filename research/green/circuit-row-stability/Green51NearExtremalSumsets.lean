import Green51PackedCircuitBasis
import Green51ShiftedSupportThreshold
import Green51TripleParityDefect

/-! # Structure of forbidden directions when the codimension-two kernel fails -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51Hyperplane
open scoped BigOperators Classical Pointwise
namespace Green51RowPacking

theorem sumset_alternative (n s : ℕ) (A : Finset (𝔽₂ n)) (density : threshold (2*s)<(A.dens:ℝ)) :
    (∃ f : (𝔽₂ n) →ₗ[F] F × F,∀ x∈f.ker,x∈A+A) ∨
      Presented (A+A)ᶜ (2*s+3) (3*n+6-5*(2*s+3)) := by
  classical
  let D := (A+A)ᶜ
  by_cases fit : ∃ f : (𝔽₂ n) →ₗ[F] F × F,∀ x∈D,f x≠0
  · obtain ⟨f,h⟩ := fit
    exact Or.inl ⟨f,fun x hx => by
      by_contra miss
      exact h x (by simpa [D] using miss) (LinearMap.mem_ker.mp hx)⟩
  right
  have short := Green51GirthFrame.girth_of_density A s density
  have h := obstructed_presentation D (2*s+3) (by omega) (by
    simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using short) fit
  simpa [D,𝔽₂,𝔽] using h

end Green51RowPacking

#print axioms Green51RowPacking.sumset_alternative
