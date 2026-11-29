import Green33ComplementExceptionalRows
import Green33BasisComplementSurplus

/-! Averaging the triple convolution over the translate cover. -/

namespace Green33Projection

open Finset Green33MixedKernel Green33ReflectionRigidity
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem shift_reindex (B : Finset G) (x : G) (e : G → ℕ) :
    (∑ a ∈ B, e (x-a)) = ∑ y, if x-y∈B then e y else 0 := by
  let flip : G ≃ G := ⟨fun y => x-y, fun y => x-y, sub_sub_cancel x, sub_sub_cancel x⟩
  have h := flip.sum_comp (fun y => if x-y∈B then e y else 0)
  change (∑ a, if x-(x-a)∈B then e (x-a) else 0) = _ at h
  simpa [sum_ite] using h

private theorem weighted_excess (B C : Finset G) (s : G) (e : G → ℕ) :
    (∑ u ∈ C, ∑ a ∈ B, e (s+u-a)) =
      ∑ y, (shiftOverlap B C (s-y)).card * e y := by
  simp_rw [shift_reindex B]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have eq u : s+u-y = (s-y)+u := by abel
  simp [eq, shiftOverlap, sum_ite]

private theorem upper_rows (B C : Finset G) (s : G) (full : B+C=univ)
    (m : ℕ) (hm : ∀ t, (shiftOverlap B C t).card ≤ m) :
    (∑ u ∈ C, ∑ v ∈ C, mix B B (s+u-v)) ≤
      B.card*C.card + m*(B.card*C.card-Fintype.card G) := by
  let e (y : G) := mix B C y - 1
  have hsum := mixed_surplus B C full
  change (∑ y, e y) + _ = _ at hsum
  have mass : ∑ y, e y = B.card*C.card - Fintype.card G := by omega
  have split (x : G) : mix B C x = e x+1 := (Nat.sub_add_cancel (mix_pos B C full x)).symm
  simp_rw [interchange B C, split, sum_add_distrib]
  rw [weighted_excess]
  have cap : (∑ y, (shiftOverlap B C (s-y)).card * e y) ≤ m*∑ y, e y := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hm (s-i))
  simp only [sum_const, nsmul_eq_mul, mul_one] at *
  rw [mass] at cap
  simp only [Nat.cast_id] at *
  rw [Nat.mul_comm C.card B.card]
  omega

private theorem lower_rows (B C : Finset G) (s : G) (basis : B+B=univ) :
    C.card*(2*C.card + mix B B s) ≤
      (∑ u ∈ C, ∑ v ∈ C, mix B B (s+u-v)) + (exceptional B C s).card + 2*C.card := by
  let F := exceptional B C s
  have two (u) (hu : u ∈ C) (v) (hv : v ∈ C) : 2 ≤ mix B B (s+u-v) +
      (if (u,v)∈F then 1 else 0) := by
    have h := cover_counts_le B basis (s+u-v)
    rw [← mix_self] at h
    by_cases he : (u,v)∈F
    · rw [if_pos he]; omega
    rw [if_neg he,add_zero]
    have none : diagonalReps B (s+u-v) = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hb,eq⟩ := mem_filter.mp ha
      exact he (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,a,hb,eq⟩)
    omega
  have point (u) (hu : u ∈ C) (v) (hv : v ∈ C) :
      2+(if u=v then mix B B s else 0) ≤
        mix B B (s+u-v)+(if (u,v)∈F then 1 else 0)+(if u=v then 2 else 0) := by
    by_cases h : u=v
    · subst v
      simp only [if_true,add_sub_cancel_right]
      omega
    simpa [h] using two u hu v hv
  have h := sum_le_sum (s := C) (fun u hu =>
    sum_le_sum (s := C) (fun v hv => point u hu v hv))
  have cardF : (∑ u ∈ C, ∑ v ∈ C, if (u,v)∈F then 1 else 0) = F.card := by
    rw [← sum_product']
    change (∑ p ∈ C ×ˢ C, if p∈F then 1 else 0) = _
    rw [← card_filter]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))
  simp only [sum_add_distrib] at h
  rw [cardF] at h
  simpa [mul_add, Nat.mul_comm, Nat.mul_assoc, F] using h

theorem averaged_row_bound (B C : Finset G) (s : G) (basis : B+B=univ) (full : B+C=univ)
    (m : ℕ) (hm : ∀ t, (shiftOverlap B C t).card ≤ m) :
    C.card*(2*C.card + mix B B s) ≤ B.card*C.card + m*(B.card*C.card-Fintype.card G) +
      (exceptional B C s).card + 2*C.card :=
  (lower_rows B C s basis).trans <|
    Nat.add_le_add_right (Nat.add_le_add_right (upper_rows B C s full m hm) _) _

#print axioms averaged_row_bound
end Green33Projection
