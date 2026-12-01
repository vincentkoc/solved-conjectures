import Green51CubicGraphSpectrumCondition
import Green51SlowRankTruncations

/-! # classification of the actual joint frequencies of three cubic graph sumsets -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

theorem attained (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) {P : (Fin 3 → F) → ℝ} (h : Admissible P) :
    PhysicalLimit K u z P := by
  let m := fun n => Module.finrank F (K n)
  obtain ⟨x,y,v,hx,hy,hv,tri,rfl⟩ := h
  obtain ⟨a,b,c,h,h₁,h₂,h₃⟩ := approximate_weights m esc hx hy hv tri
  have existsL (n : ℕ) : ∃ L : K n →ₗ[F] (Fin 3 → K n),PairRanks L (a n) (b n) (c n) :=
    (rank_triples_iff (capacity_schedule (m n) (h n).1 (h n).2.1 (h n).2.2.1)).mpr (h n).2.2.2
  choose L ranks using existsL
  have gap := gap_schedule m (fun n => maximumRank (L n)) esc (fun n => by
    rw [maximumRank,(ranks n).1,(ranks n).2.1,(ranks n).2.2]
    exact max_le (h n).1 (max_le (h n).2.1 (h n).2.2.1))
  refine ⟨L,gap,?_⟩
  intro w
  have err := model_error K u z nu L a b c _ m (fun _ => rfl) ranks (fun n => maximum_bounds (ranks n)) gap w
  simpa only [sub_add_cancel,zero_add] using err.add (mix_limit a b c h₁ h₂ h₃ w)

theorem original (esc : Tendsto (fun n => Module.finrank F (K n)) atTop atTop)
    (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0) (P : (Fin 3 → F) → ℝ) :
    PhysicalLimit K u z P ↔ Admissible P :=
  ⟨original_necessary K u z nu,attained K esc u z nu⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.attained
#print axioms Green51TripleCubicSpectra.original
