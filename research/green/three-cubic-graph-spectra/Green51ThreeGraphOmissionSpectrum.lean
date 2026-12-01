import Green51ContinuousCubicObservations
import Green51CubicGraphSharpOmissionGap

/-! # complete spectrum when only the scalar omission frequency converges -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

theorem scalar (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) (v : ℝ) :
    StatisticLimit K u z (fun P => P 0) v ↔ ∃ x y l : ℝ,x∈Weights ∧ y∈Weights ∧ l∈Weights ∧
      MultiplicativeTriangle x y l ∧ (1+x+y+l)/8=v := by
  rw [continuous_test K esc u z nu _ (continuous_apply _) v]
  constructor
  · rintro ⟨P,⟨x,y,l,hx,hy,hl,tri,rfl⟩,eq⟩
    exact ⟨x,y,l,hx,hy,hl,tri,(zero_word x y l).symm.trans eq⟩
  · rintro ⟨x,y,l,hx,hy,hl,tri,eq⟩
    exact ⟨mix x y l,⟨x,y,l,hx,hy,hl,tri,rfl⟩,(zero_word x y l).trans eq⟩

theorem scalar_gap (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) {v : ℝ}
    (h : StatisticLimit K u z (fun P => P 0) v) : 1/8 ≤ v ∧ (v=1/2 ∨ v ≤ 3/8) := by
  obtain ⟨P,good,rfl⟩ := (continuous_test K esc u z nu _ (continuous_apply _) v).mp h
  exact extremal_gap good

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.scalar
#print axioms Green51TripleCubicSpectra.scalar_gap
