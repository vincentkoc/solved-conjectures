import Green51CubicGraphLimitingSpectrum
import Green51CubicOmissionSpectrumEdges

/-! # attainment of the first two omission frequencies and the lower endpoint -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

theorem sharp_obstructions (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0)
    {P : (Fin 3 → F) → ℝ} (h : PhysicalLimit K u z P) :
    1/8 ≤ P 0 ∧ (P 0=1/2 ∨ P 0 ≤ 3/8) := extremal_gap (original_necessary K u z nu h)

theorem endpoints_attained (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) :
    (∃ P,PhysicalLimit K u z P ∧ P 0=1/8) ∧ (∃ P,PhysicalLimit K u z P ∧ P 0=3/8) ∧
    (∃ P,PhysicalLimit K u z P ∧ P 0=1/2) := by
  have zero : (0:ℝ)∈Weights := Or.inl rfl
  have one : (1:ℝ)∈Weights := Or.inr ⟨0,by norm_num [weight]⟩
  refine ⟨⟨mix 0 0 0,attained K esc u z nu ?_,by rw [zero_word];norm_num⟩,
    ⟨mix 1 (1/2) (1/2),attained K esc u z nu second_value.1,second_value.2⟩,
    ⟨mix 1 1 1,attained K esc u z nu ?_,by rw [zero_word];norm_num⟩⟩
  · exact ⟨0,0,0,zero,zero,zero,by norm_num [MultiplicativeTriangle],rfl⟩
  · exact ⟨1,1,1,one,one,one,by norm_num [MultiplicativeTriangle],rfl⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.sharp_obstructions
#print axioms Green51TripleCubicSpectra.endpoints_attained
