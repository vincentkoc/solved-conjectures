import Erdos722CommonBlockSizeBias

/-! The old block image and the forced point permutation have an exact product counting law. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem old_image_joint_sum {A B : Finset X} {k : ℕ} (sa : A.card=k) (sb : B.card=k)
    (f : Finset X → Perm X → ℝ) :
    (∑ g : Perm X,f (A.map g.toEmbedding) (forceBlock A B g)) =
      ∑ C∈(univ : Finset X).powersetCard k,∑ h∈imageFibre A B,f C h := by
  let S := (univ : Finset X).powersetCard k
  have member (g : Perm X) : A.map g.toEmbedding∈S := mem_powersetCard.mpr ⟨subset_univ _,by simpa using sa⟩
  calc
    _ = ∑ g : Perm X,∑ C∈S,if A.map g.toEmbedding=C then f C (forceBlock A B g) else 0 := by
      apply sum_congr rfl
      intro g _
      simp [member]
    _ = ∑ C∈S,∑ g∈imageFibre A C,f C (forceBlock A B g) := by
      rw [sum_comm]
      simp only [imageFibre,sum_filter]
    _ = _ := by
      apply sum_congr rfl
      intro C hC
      exact forced_fibre_sum A C B ((mem_powersetCard.mp hC).2.trans sb.symm) (f C)

theorem fibre_sample_card {A B : Finset X} {k : ℕ} (sa : A.card=k) (sb : B.card=k) :
    (Fintype.card X).choose k*(imageFibre A B).card=Fintype.card (Perm X) := by
  have h := force_total sa sb (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
  exact_mod_cast h.symm

#print axioms old_image_joint_sum
#print axioms fibre_sample_card
end
end Erdos722.PoissonOverlap
