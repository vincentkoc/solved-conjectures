import Erdos722RealOverlapBound
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.CastCard

/-! # Puncturing a constant-weight family at the critical overlap -/
namespace Erdos722.RefinementPacking
open Finset
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

private theorem cancel_puncture {l u n : ℝ} (hu : 0<u) (hn : n<u)
    (bound : l*((n-1)^2-(u-1)*(n^2/u-1))≤(u-1)*((n-1)-(n^2/u-1))) :
    l*(u-n)≤n*(u-1) := by
  have coeff : ((n-1)^2-(u-1)*(n^2/u-1))*u=(u-n)^2 := by field_simp; ring
  have side : ((n-1)-(n^2/u-1))*u=n*(u-n) := by field_simp; ring
  have h := mul_le_mul_of_nonneg_right bound hu.le
  rw [mul_assoc,coeff,mul_assoc,side] at h
  apply le_of_mul_le_mul_right (a:=u-n) _ (sub_pos.mpr hn)
  nlinarith only [h]

theorem critical_column (W : Finset I) (U : Finset X) (F : I → Finset X) {N : ℕ}
    (small : N<U.card) (positive : 0<N) (sub : ∀ i∈W,F i⊆U) (size : ∀ i∈W,(F i).card=N)
    (cap : ∀ i∈W,∀ j∈W,i≠j → ((F i∩F j).card:ℝ)≤(N:ℝ)^2/U.card)
    {x : X} (hx : x∈U) :
    (((W.filter fun i => x∈F i).card:ℝ))*((U.card:ℝ)-N) ≤ N*((U.card:ℝ)-1) := by
  let L := W.filter fun i => x∈F i
  have hu : 1≤U.card := card_pos.mpr ⟨x,hx⟩
  by_cases empty : L.Nonempty
  · have sh (i : I) (hi : i∈L) : (F i).erase x⊆U.erase x :=
      erase_subset_erase _ (sub i (mem_filter.mp hi).1)
    have sz (i : I) (hi : i∈L) : ((F i).erase x).card=N-1 := by
      rw [card_erase_of_mem (mem_filter.mp hi).2,size i (mem_filter.mp hi).1]
    have bound (i : I) (hi : i∈L) (j : I) (hj : j∈L) (ne : i≠j) :
        (((F i).erase x ∩ (F j).erase x).card:ℝ)≤(N:ℝ)^2/U.card-1 := by
      have eq : (F i).erase x ∩ (F j).erase x=(F i∩F j).erase x := by ext; simp; tauto
      rw [eq,cast_card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)]
      exact sub_le_sub_right (cap i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne) _
    have h := real_overlap_bound L empty (U.erase x) (fun i => (F i).erase x) sh sz bound
    rw [cast_card_erase_of_mem hx,Nat.cast_sub positive,Nat.cast_one] at h
    exact cancel_puncture (by exact_mod_cast (show 0<U.card by omega)) (by exact_mod_cast small) h
  · have e : L.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp empty)
    change (L.card:ℝ)*_≤_
    rw [e,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hu))

/-- Even equality at the critical overlap permits only linearly many rows when their density is fixed. -/
theorem critical_packing (W : Finset I) (U : Finset X) (F : I → Finset X) {N : ℕ}
    (small : N<U.card) (positive : 0<N) (sub : ∀ i∈W,F i⊆U) (size : ∀ i∈W,(F i).card=N)
    (cap : ∀ i∈W,∀ j∈W,i≠j → ((F i∩F j).card:ℝ)≤(N:ℝ)^2/U.card) :
    (W.card:ℝ)*((U.card:ℝ)-N)≤U.card*((U.card:ℝ)-1) := by
  have total : (∑ x∈U,(W.filter fun i => x∈F i).card)=W.card*N := by
    calc _ = ∑ i∈W,(U.filter fun x => x∈F i).card :=
           sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
         _ = ∑ _i∈W,N := sum_congr rfl fun i hi => by simp [filter_mem_eq_inter,inter_eq_right.mpr (sub i hi),size i hi]
         _ = _ := by simp
  have h := sum_le_sum (s:=U) (fun x hx => critical_column W U F small positive sub size cap hx)
  rw [←sum_mul,←Nat.cast_sum,total,Nat.cast_mul,sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right (a:=(N:ℝ)) _ (by exact_mod_cast positive)
  nlinarith only [h]

#print axioms critical_packing
end Erdos722.RefinementPacking
