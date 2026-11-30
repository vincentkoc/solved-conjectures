import Green60ShortCircleMultiplicity
import Green60SquareSumsetFibres
import FormalConjectures.GreensOpenProblems.«60»

/-! # Square sumsets with roots in an interval -/

namespace Green60SquareWindowExpansion

open Finset Real Green60NormalizedCircleFibre Green60SquareSumsetFibres Green60CircleRootSums
open scoped Pointwise

theorem square_window {β : ℝ} (hb : 2/3<β) :
    ∃ C : ℝ, 0<C ∧ ∀ N h : ℕ, 0<N → ∀ S : Finset ℕ,
      (∀ n∈S,IsSquare n) → (∀ n∈S,N≤Nat.sqrt n ∧ Nat.sqrt n≤N+h) →
        (S.card:ℝ)^2 ≤ C*(window N h:ℝ)^β*((S+S).card:ℝ) := by
  obtain ⟨C,pos,uniform⟩ := Green60ShortCircleMultiplicity.uniform hb
  refine ⟨2*C,by positivity,?_⟩
  intro N h npos S square localized
  let A := S.image Nat.sqrt
  obtain ⟨image,card⟩ := sqrt_model S square
  have inside : A⊆Icc N (N+h) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr (localized n hn)
  have counting := count A
  change A.card^2 ≤ ∑ s∈squares A+squares A, 2*(pairs A s).card at counting
  change squares A=S at image
  change A.card=S.card at card
  rw [image,card] at counting
  have cast : (S.card:ℝ)^2≤∑ s∈S+S,2*((pairs A s).card:ℝ) := by exact_mod_cast counting
  calc
    _ ≤ _ := cast
    _ ≤ ∑ _s∈S+S,2*(C*(window N h:ℝ)^β) := sum_le_sum fun s _ => by
      gcongr
      exact uniform N h npos A inside s
    _ = _ := by simp [mul_comm,mul_assoc,mul_left_comm]

end Green60SquareWindowExpansion

#print axioms Green60SquareWindowExpansion.square_window
