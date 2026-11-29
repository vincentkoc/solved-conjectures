import Erdos722OverlapVarianceBrackets

/-! The variance gives simultaneous lower and upper discrepancy witnesses for every pair of designs. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv
noncomputable section

theorem discrepancy_product {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) {a b : ℝ}
    (range : ∀ g : Perm (Fin v),a≤common D T g ∧ (common D T g:ℝ)≤b) :
    mean5 v*(1+correction v)≤(b-mean5 v)*(mean5 v-a) := by
  let N : ℝ := Fintype.card (Perm (Fin v))
  have np : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have raw := sum_le_sum (s:=(univ : Finset (Perm (Fin v)))) (fun g _ => show
      (common D T g:ℝ)^2≤(a+b)*(common D T g)-a*b by
    have pos := mul_nonneg (sub_nonneg.mpr (range g).1) (sub_nonneg.mpr (range g).2)
    linarith only [pos])
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,raw_second large d t,five_mean large d t] at raw
  have eq : secondFactor v=mean5 v+(1+correction v) := by linarith only [closed_second_factor large]
  rw [eq] at raw
  apply le_of_mul_le_mul_left (a:=N) _ np
  dsimp only [N]
  linarith only [raw]

theorem extreme_relabellings {v : ℕ} (large : 10≤v) {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign 3 5) (t : T.IsBlockDesign 3 5) :
    ∃ l u : Perm (Fin v),(∀ g,common D T l≤common D T g ∧ common D T g≤common D T u) ∧
      (common D T l:ℝ)<mean5 v ∧ mean5 v<(common D T u:ℝ) ∧
      mean5 v*(1+correction v)≤((common D T u:ℝ)-mean5 v)*(mean5 v-common D T l) := by
  obtain ⟨l,_,lo⟩ := exists_min_image univ (common D T) univ_nonempty
  obtain ⟨u,_,hi⟩ := exists_max_image univ (common D T) univ_nonempty
  have span (g) := And.intro (lo g (mem_univ _)) (hi g (mem_univ _))
  have prod := discrepancy_product large d t (a:=(common D T l:ℝ)) (b:=(common D T u:ℝ))
    (fun g => ⟨Nat.cast_le.mpr (span g).1,Nat.cast_le.mpr (span g).2⟩)
  have vv : (10:ℝ)≤v := by exact_mod_cast large
  have pos : 0<mean5 v := by linarith only [vv,mean5_lower vv]
  have pp := (mul_pos pos (show 0<1+correction v by linarith only [correction_pos vv])).trans_le prod
  rcases mul_pos_iff.mp pp with ⟨x,y⟩|⟨x,y⟩
  · exact ⟨l,u,span,by linarith only [y],by linarith only [x],prod⟩
  · have cmp : (common D T l:ℝ)≤common D T u := Nat.cast_le.mpr (span u).1
    linarith only [x,y,cmp]

#print axioms discrepancy_product
#print axioms extreme_relabellings
end
end Erdos722.GlobalOverlap
