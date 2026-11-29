import Erdos722ExactSecondHitMass
import Erdos722CenteredTargetVariance

/-! The first two moments of the literal intersection after relabelling all points. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv BlockRefinements
noncomputable section

def common {X : Type*} [DecidableEq X] (D T : Finset (Finset X)) (g : Perm X) :=
  (D.image (map g.toEmbedding) ∩ T).card

theorem common_score {X : Type*} [Fintype X] [DecidableEq X] (D T : Finset (Finset X)) (g : Perm X) :
    common D T g=overlapScore D T g := by
  let S := D.filter fun B => B.map g.toEmbedding∈T
  have image : S.image (map g.toEmbedding)=D.image (map g.toEmbedding)∩T := by
    ext C
    constructor
    · intro h
      obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      obtain ⟨hb,hit⟩ := mem_filter.mp hB
      exact mem_inter.mpr ⟨mem_image_of_mem _ hb,hit⟩
    · intro h
      obtain ⟨mem,hit⟩ := mem_inter.mp h
      obtain ⟨B,hb,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hb,hit⟩,rfl⟩
  have eq := (congrArg card image).symm.trans (card_image_of_injective S (map_injective g.toEmbedding))
  simpa only [common,overlapScore,loadAt,blockHit,mem_filter,mem_univ,true_and,S] using eq

theorem five_mean {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    (∑ g : Perm (Fin v),(common D T g:ℝ))=Fintype.card (Perm (Fin v))*mean5 v := by
  have e := overlap_first d t.1 (by decide) (by rw [Fintype.card_fin];omega)
  rw [Fintype.card_fin] at e
  have eq : (((v-3).choose 2:ℕ):ℝ)*(∑ g : Perm (Fin v),(overlapScore D T g:ℝ))=
      Fintype.card (Perm (Fin v))*(T.card:ℝ) := by exact_mod_cast e
  rw [cast_choose (by omega),Nat.cast_sub (by omega : 3≤v),Nat.cast_ofNat,five_size (by omega) t] at eq
  norm_num [falling,Nat.factorial] at eq
  simp_rw [common_score]
  unfold mean5 density5
  rw [←mul_assoc,mul_div_assoc',eq_div_iff (mul_ne_zero (by linarith only [show (10:ℝ)≤v by exact_mod_cast large])
    (by linarith only [show (10:ℝ)≤v by exact_mod_cast large]))]
  linarith only [eq]

theorem raw_second {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    (∑ g : Perm (Fin v),(common D T g:ℝ)^2)=(∑ g : Perm (Fin v),(common D T g:ℝ))*secondFactor v := by
  have eq := load_square D (blockHit T)
  have total := load_total D (blockHit T) univ
  simp only [univ_inter] at total
  have q : (∑ g : Perm (Fin v),(overlapScore D T g:ℝ)^2)=∑ A∈D,∑ B∈D,((blockHit T A∩blockHit T B).card:ℝ) := by exact_mod_cast eq
  have m : (∑ g : Perm (Fin v),(overlapScore D T g:ℝ))=∑ A∈D,((blockHit T A).card:ℝ) := by exact_mod_cast total
  simp_rw [common_score]
  rw [q,sum_congr rfl (fun A ha => pair_row large d t ha),←sum_mul,←m]

theorem variance_from_classes {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    (∑ g : Perm (Fin v),((common D T g:ℝ)-mean5 v)^2)=
      Fintype.card (Perm (Fin v))*mean5 v*(secondFactor v-mean5 v) := by
  have m := five_mean large d t
  rw [centered_square_sum (fun g => (common D T g:ℝ)) m,raw_second large d t,m]
  ring

#print axioms common
#print axioms common_score
#print axioms five_mean
#print axioms raw_second
#print axioms variance_from_classes
end
end Erdos722.GlobalOverlap
