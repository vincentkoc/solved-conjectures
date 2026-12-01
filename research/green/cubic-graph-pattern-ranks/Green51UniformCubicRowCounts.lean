import Green51CubicRowSignatures
import Green51CubicTraceKernel

/-! # uniform row counts on every attainable hit pattern -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51CubicOmissions
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {K I : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem translated_count (A : K →ₗ[F] (I → F)) (p w : I → F) :
    (univ.filter (fun x => A x+p=w)).card=if w-p∈A.range then 2^Module.finrank F A.ker else 0 := by
  classical
  by_cases hw : w-p∈A.range
  · rw [if_pos hw,←zero_count A]
    obtain ⟨s,hs⟩ := hw
    have eq (t : K) : A t+p=w ↔ A (t-s)=0 := by
      simp only [map_sub,sub_eq_zero,hs,eq_sub_iff_add_eq]
    refine Finset.card_bij' (fun t _ => t-s) (fun v _ => v+s) ?_ ?_ ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(eq t).mp (mem_filter.mp ht).2⟩
    · intro v hv
      apply mem_filter.mpr
      exact ⟨mem_univ _,(eq (v+s)).mpr (by simpa only [add_sub_cancel_right] using (mem_filter.mp hv).2)⟩
    · intro t _; exact sub_add_cancel _ _
    · intro v _; exact add_sub_cancel_right _ _
  · rw [if_neg hw,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun t ht => hw ⟨t,(eq_sub_iff_add_eq).mpr (mem_filter.mp ht).2⟩

theorem count_signatures (u : I → K) (L : I → K →+ K) {h : K} (nh : h≠0) (w : I → F) :
    (univ.filter (fun y => flag u L h y=w)).card =
      if ∀ S : Finset I,(∑ i∈S,(u i)⁻¹)=0 → ∑ i∈S,(w i-flag u L h 0 i)=0 then
        2^Module.finrank F (rightMap u 0 0).ker else 0 := by
  classical
  let A := rightMap u 0 0
  have h3 := pow_ne_zero 3 nh
  have changeVar : (univ.filter (fun y => flag u L h y=w)).card =
      (univ.filter (fun t => A t+flag u L h 0=w)).card := by
    refine Finset.card_bij' (fun y _ => y/h^3) (fun t _ => t*h^3) ?_ ?_ ?_ ?_
    · intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [←row_flag u L nh,div_mul_cancel₀ _ h3]
      exact (mem_filter.mp hy).2
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(row_flag u L nh t).trans (mem_filter.mp ht).2⟩
    · intro y _; exact div_mul_cancel₀ _ h3
    · intro t _; exact mul_div_cancel_right₀ _ h3
  rw [changeVar,translated_count]
  have rel := right_range u 0 0 (w-flag u L h 0)
  simp only [A,rel,Pi.sub_apply]

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.translated_count
#print axioms Green51CubicRelationRanks.count_signatures
