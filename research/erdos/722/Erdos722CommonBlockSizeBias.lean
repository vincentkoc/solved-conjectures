import Erdos722ForcedBlockFibre
import Erdos722GlobalOverlapMoments

/-! An exact size-biased coupling for the common blocks of two uniformly sized families. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap BlockRefinements
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

theorem force_total {A B : Finset X} {k : ℕ} (sa : A.card=k) (sb : B.card=k) (f : Perm X → ℝ) :
    ∑ g : Perm X, f (forceBlock A B g) =
      ((Fintype.card X).choose k:ℝ) * ∑ g∈imageFibre A B,f g := by
  let K := (univ : Finset X).powersetCard k
  have contains (g : Perm X) : A.map g.toEmbedding ∈ K := mem_powersetCard.mpr ⟨subset_univ _,by simpa using sa⟩
  calc
    _ = ∑ g : Perm X, ∑ C∈K, if A.map g.toEmbedding=C then f (forceBlock A B g) else 0 := by
      apply sum_congr rfl
      intro g _
      simp [contains]
    _ = ∑ C∈K, ∑ g∈imageFibre A C,f (forceBlock A B g) := by
      rw [sum_comm]
      simp only [imageFibre,sum_filter]
    _ = ∑ _C∈K, ∑ g∈imageFibre A B,f g := by
      apply sum_congr rfl
      intro C hC
      exact forced_fibre_sum A C B ((mem_powersetCard.mp hC).2.trans sb.symm) f
    _ = _ := by simp [K,nsmul_eq_mul]

private theorem joint_hits (D T : Finset (Finset X)) (f : Perm X → ℝ) :
    ∑ A∈D,∑ B∈T,∑ g∈imageFibre A B,f g =
      ∑ g : Perm X,(common D T g:ℝ)*f g := by
  simp only [imageFibre,sum_filter]
  simp_rw [sum_comm (s:=T) (t:=univ)]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  simp only [sum_ite_eq]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  congr 1
  rw [common_score]
  simp only [overlapScore,loadAt,blockHit,mem_filter,mem_univ,true_and]

/-- Forcing a uniformly sampled pair of blocks weights each relabelling by its literal overlap. -/
theorem common_size_bias {D T : Finset (Finset X)} {k : ℕ}
    (d : ∀ A∈D,A.card=k) (t : ∀ B∈T,B.card=k) (f : ℕ → ℝ) :
    ∑ A∈D,∑ B∈T,∑ g : Perm X,f (common D T (forceBlock A B g)) =
      ((Fintype.card X).choose k:ℝ) * ∑ g : Perm X,(common D T g:ℝ)*f (common D T g) := by
  let F (g : Perm X) := f (common D T g)
  calc
    _ = ∑ A∈D, ∑ B∈T, ((Fintype.card X).choose k:ℝ) * ∑ g∈imageFibre A B,F g := by
      apply sum_congr rfl
      intro A hA
      exact sum_congr rfl fun B hB => force_total (d A hA) (t B hB) F
    _ = _ := by simp_rw [←mul_sum]; rw [joint_hits]

#print axioms force_total
#print axioms common_size_bias
end
end Erdos722.PoissonOverlap
