import Green51RootedMissingSums
import Green51ForbiddenNeighbourCounts

/-! # Reduction of every possible edited label to the same root -/

open scoped Pointwise

open Finset Green53BasisHoles Green51BalancedOmissions Green51UniformSliceSpectrum
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

theorem twice {n : ℕ} (x : Cube n) (A : Finset (Cube n)) : Green51BalancedOmissions.translate x (Green51BalancedOmissions.translate x A)=A := by
  ext y;simp only [mem_translate,add_assoc,ZModModule.add_self,add_zero]

theorem erased_translate {n : ℕ} (x : Cube n) (A : Finset (Cube n)) :
    (Green51BalancedOmissions.translate x A).erase 0=Green51BalancedOmissions.translate x (A.erase x) := by
  ext y
  simp only [mem_translate,mem_erase,ne_eq,add_eq_right]

theorem translate_double {n : ℕ} (x : Cube n) (A : Finset (Cube n)) :
    Green51BalancedOmissions.translate x A+Green51BalancedOmissions.translate x A=A+A := by
  have q : Green51BalancedOmissions.translate x A=({x}:Finset (Cube n))+A := by
    rw [←joint_translates];simp
  rw [q,add_add_add_comm,singleton_add_singleton,ZModModule.add_self]
  exact zero_add _

theorem fresh_translate {n : ℕ} (x : Cube n) (A : Finset (Cube n)) :
    fresh_points (Green51BalancedOmissions.translate x A) 0=Green51BalancedOmissions.translate x (fresh_points A x) := by
  ext y
  simp only [fresh_points,erased_translate,mem_translate,mem_filter,translate_double,zero_add,
    add_left_comm x y,ZModModule.add_self,add_zero]

theorem influence_at_origin {n : ℕ} (A : Finset (Cube n)) (x : Cube n) :
    influence (Green51BalancedOmissions.translate x A) 0=influence A x := by rw [influence,fresh_translate,translate_card];rfl

theorem translated_count {n s : ℕ} (P : Finset (Cube n)→Prop) [DecidablePred P] (x : Cube n) :
    ((slice n s).filter fun A => P (Green51BalancedOmissions.translate x A)).card=((slice n s).filter P).card := by
  classical
  apply card_bij' (fun A _ => Green51BalancedOmissions.translate x A) (fun B _ => Green51BalancedOmissions.translate x B)
  · intro A hA
    obtain ⟨mem,h⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [translate_card];exact (mem_powersetCard.mp mem).2⟩,h⟩
  · intro B hB
    obtain ⟨mem,h⟩ := mem_filter.mp hB
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [translate_card];exact (mem_powersetCard.mp mem).2⟩,?_⟩
    simpa only [twice] using h
  · intro A _;exact twice x A
  · intro B _;exact twice x B

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.twice
#print axioms Green51RootedSumsetInfluence.erased_translate
#print axioms Green51RootedSumsetInfluence.translate_double
#print axioms Green51RootedSumsetInfluence.fresh_translate
#print axioms Green51RootedSumsetInfluence.influence_at_origin
#print axioms Green51RootedSumsetInfluence.translated_count
