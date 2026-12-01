import Green51CubicTriangleShears
import Green51ClosedCubicRankSpectrum

/-! # the dimension gap and limiting frequencies for three cubic graphs -/

open scoped Pointwise

open Filter Green51FibreBalance
open scoped Topology

namespace Green51TripleCubicSpectra

noncomputable def maximumRank {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra F E]
    (L : E →ₗ[F] (Fin 3 → E)) : ℕ :=
  max (rankOf (differenceMap L 0 1)) (max (rankOf (differenceMap L 0 2)) (rankOf (differenceMap L 1 2)))

theorem maximum_bounds {E : Type*} [Field E] [Fintype E] [CharP E 2] [Algebra F E]
    {L : E →ₗ[F] (Fin 3 → E)} {a b c : ℕ} (h : PairRanks L a b c) :
    a ≤ maximumRank L ∧ b ≤ maximumRank L ∧ c ≤ maximumRank L := by
  rw [maximumRank,h.1,h.2.1,h.2.2]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

variable (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,Fintype (K n)] [∀ n,CharP (K n) 2]
  [∀ n,Algebra F (K n)] [∀ n,DecidableEq (K n)]

def PhysicalLimit (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (P : (Fin 3 → F) → ℝ) : Prop :=
  ∃ L : ∀ n,K n →ₗ[F] (Fin 3 → K n),
    Tendsto (fun n => Module.finrank F (K n)-maximumRank (L n)*8) atTop atTop ∧
    ∀ w,Tendsto (fun n => observed (u n) (z n) (L n) w) atTop (𝓝 (P w))

theorem original_necessary (u : ∀ n,K n) (z : ∀ n,Fin 3 → K n) (nu : ∀ n,u n≠0)
    {P : (Fin 3 → F) → ℝ} (h : PhysicalLimit K u z P) : Admissible P := by
  obtain ⟨L,gap,lim⟩ := h
  let a := fun n => rankOf (differenceMap (L n) 0 1)
  let b := fun n => rankOf (differenceMap (L n) 0 2)
  let c := fun n => rankOf (differenceMap (L n) 1 2)
  have r (n : ℕ) : PairRanks (L n) (a n) (b n) (c n) := ⟨rfl,rfl,rfl⟩
  apply necessary a b c P
  · intro n
    obtain ⟨f,g,ef,eg,es⟩ := pair_ranks_fit (L n) (r n)
    rw [←ef,←eg,←es]
    exact rank_triangle f g
  · intro w
    have err := model_error K u z nu L a b c _ _ (fun _ => rfl) r (fun n => maximum_bounds (r n)) gap w
    simpa only [sub_sub_cancel,sub_zero] using (lim w).sub err

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.maximum_bounds
#print axioms Green51TripleCubicSpectra.original_necessary
