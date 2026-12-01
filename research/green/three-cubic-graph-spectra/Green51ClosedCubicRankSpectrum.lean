import Green51CubicThreeCorrelationCoordinates
import Green51MultiplicativeRankTriangles

/-! # the closed set of joint laws from rank triangles -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

def Admissible (P : (Fin 3 → F) → ℝ) : Prop := ∃ x y z : ℝ,
  x∈Weights ∧ y∈Weights ∧ z∈Weights ∧ MultiplicativeTriangle x y z ∧ P=mix x y z

theorem necessary (a b c : ℕ → ℕ) (P : (Fin 3 → F) → ℝ) (tri : ∀ n,Triangle (a n) (b n) (c n))
    (lim : ∀ w,Tendsto (fun n => law (a n) (b n) (c n) w) atTop (𝓝 (P w))) : Admissible P := by
  obtain ⟨hx,hy,hz⟩ := coordinates a b c P lim
  have closed (f : ℕ → ℕ) {x : ℝ} (h : Tendsto (fun n => weight (f n)) atTop (𝓝 x)) : x∈Weights :=
    closed_weights.mem_of_tendsto h (Eventually.of_forall (fun n => Or.inr ⟨f n,rfl⟩))
  refine ⟨_,_,_,closed a hx,closed b hy,closed c hz,?_,?_⟩
  · have tr := fun n => triangle_iff.mp (tri n)
    exact ⟨le_of_tendsto_of_tendsto' (hy.mul hz) hx (fun n => (tr n).1),
      le_of_tendsto_of_tendsto' (hx.mul hz) hy (fun n => (tr n).2.1),
      le_of_tendsto_of_tendsto' (hx.mul hy) hz (fun n => (tr n).2.2)⟩
  · funext w
    exact tendsto_nhds_unique (lim w) (mix_limit a b c hx hy hz w)

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.necessary
