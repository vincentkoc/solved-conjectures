import Erdos722MarkedPairForcing
import Erdos722IntersectionSphereCount

/-! Exact weighted counting for a permutation conditioned to send a prescribed marked pair to its target. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv PoissonOverlap GlobalOverlap
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem marked_force_total {A B C D : Finset X} {a b i : ℕ}
    (sa : A.card=a) (sb : B.card=b) (sc : C.card=a) (sd : D.card=b)
    (src : (B∩A).card=i) (dst : (D∩C).card=i) (f : Perm X → ℝ) :
    ∑ g : Perm X,f (forceMarked A B C D g) =
      (((Fintype.card X).choose a*(a.choose i*((Fintype.card X)-a).choose (b-i)) : ℕ) : ℝ)*
        ∑ g∈pairFibre A C B D,f g := by
  classical
  let K := (univ : Finset X).powersetCard a
  let F := fun g => f (forceMarked A B C D g)
  let W := ∑ g∈pairFibre A C B D,f g
  have ij : i≤b := by rw [←src,←sb];exact card_le_card inter_subset_left
  have validA (g : Perm X) : A.map g.toEmbedding∈K :=
    mem_powersetCard.mpr ⟨subset_univ _,by simpa using sa⟩
  have validB (P : Finset X) (g : Perm X) (hg : g∈imageFibre A P) :
      B.map g.toEmbedding∈sphere univ P b i := by
    have im : A.map g.toEmbedding=P := (mem_filter.mp hg).2
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa using sb⟩,?_⟩
    rw [←im,←map_inter,card_map,src]
  have second (P : Finset X) :
      ∑ g∈imageFibre A P,F g =
        ∑ Q∈sphere univ P b i,∑ g∈pairFibre A P B Q,F g := by
    calc
      _ = ∑ g∈imageFibre A P,∑ Q∈sphere univ P b i,if B.map g.toEmbedding=Q then F g else 0 := by
        apply sum_congr rfl
        intro g hg
        simp [validB P g hg]
      _ = _ := by rw [sum_comm];simp only [pairFibre,sum_filter]
  calc
    _ = ∑ g : Perm X,∑ P∈K,if A.map g.toEmbedding=P then F g else 0 := by
      apply sum_congr rfl
      intro g _
      simp [F,validA]
    _ = ∑ P∈K,∑ g∈imageFibre A P,F g := by rw [sum_comm];simp only [imageFibre,sum_filter]
    _ = ∑ P∈K,∑ Q∈sphere univ P b i,∑ g∈pairFibre A P B Q,F g :=
      sum_congr rfl fun P _ => second P
    _ = ∑ P∈K,∑ _Q∈sphere univ P b i,W := by
      apply sum_congr rfl
      intro P hp
      apply sum_congr rfl
      intro Q hq
      have hs := mem_filter.mp hq
      exact forced_marked_fibre_sum A B P Q C D
        ⟨(mem_powersetCard.mp hp).2.trans sc.symm,(mem_powersetCard.mp hs.1).2.trans sd.symm,
          hs.2.trans dst.symm⟩ f
    _ = ∑ _P∈K,((a.choose i*((Fintype.card X)-a).choose (b-i) : ℕ) : ℝ)*W := by
      apply sum_congr rfl
      intro P hp
      have sz : P.card=a := (mem_powersetCard.mp hp).2
      simp [sphere_card (subset_univ P) ij,sz,nsmul_eq_mul]
    _ = _ := by simp [K,W,nsmul_eq_mul,mul_assoc]

def markedWinners (S T : Finset (Finset X × Finset X)) (g : Perm X) :=
  S.filter fun s => (s.1.map g.toEmbedding,s.2.map g.toEmbedding)∈T

private theorem joint_marked_hits (S T : Finset (Finset X × Finset X)) (f : Perm X → ℝ) :
    ∑ s∈S,∑ t∈T,∑ g∈pairFibre s.1 t.1 s.2 t.2,f g =
      ∑ g : Perm X,((markedWinners S T g).card:ℝ)*f g := by
  classical
  calc
    _ = ∑ s∈S,∑ t∈T,∑ g : Perm X,
          if (s.1.map g.toEmbedding,s.2.map g.toEmbedding)=t then f g else 0 := by
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      rw [←sum_filter]
      congr 1
      ext g
      simp [pairFibre,imageFibre,Prod.ext_iff]
    _ = ∑ g : Perm X,∑ s∈S,∑ t∈T,
          if (s.1.map g.toEmbedding,s.2.map g.toEmbedding)=t then f g else 0 := by
      simp_rw [sum_comm (s:=T) (t:=univ)]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro g _
      simp only [sum_ite_eq]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl

/-- Forcing a uniformly chosen admissible source-target pair weights an unconditioned relabelling
by its number of winning source pairs. The two block sizes and their intersection size can differ. -/
theorem marked_size_bias {S T : Finset (Finset X × Finset X)} {a b i : ℕ}
    (source : ∀ s∈S,s.1.card=a ∧ s.2.card=b ∧ (s.2∩s.1).card=i)
    (target : ∀ t∈T,t.1.card=a ∧ t.2.card=b ∧ (t.2∩t.1).card=i) (f : ℕ → ℝ) :
    ∑ s∈S,∑ t∈T,∑ g : Perm X,f (markedWinners S T (forceMarked s.1 s.2 t.1 t.2 g)).card =
      (((Fintype.card X).choose a*(a.choose i*((Fintype.card X)-a).choose (b-i)) : ℕ) : ℝ)*
        ∑ g : Perm X,((markedWinners S T g).card:ℝ)*f (markedWinners S T g).card := by
  let F := fun g => f (markedWinners S T g).card
  calc
    _ = ∑ s∈S,∑ t∈T,(((Fintype.card X).choose a*(a.choose i*((Fintype.card X)-a).choose (b-i)) : ℕ) : ℝ)*
          ∑ g∈pairFibre s.1 t.1 s.2 t.2,F g := by
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro t ht
      obtain ⟨sa,sb,src⟩ := source s hs
      obtain ⟨sc,sd,dst⟩ := target t ht
      exact marked_force_total sa sb sc sd src dst F
    _ = _ := by simp_rw [←mul_sum];rw [joint_marked_hits]

#print axioms marked_force_total
#print axioms markedWinners
#print axioms marked_size_bias
end
end Erdos722.OddRegularPoisson
