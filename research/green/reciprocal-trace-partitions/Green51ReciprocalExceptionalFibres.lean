import Green51InverseSubspaceCounts

/-! # Directions with vanishing reciprocal sum at the origin -/

open scoped Pointwise

open Finset
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem fibre_size (s : ℕ) (h : Fin s → K) (z : K) :
    (univ.filter (fun a => subspaceMap s h a=z)).card ≤ 2^s := by
  classical
  let A := univ.filter (fun a => subspaceMap s h a=z)
  change A.card ≤ _
  by_cases hA : A.Nonempty
  · obtain ⟨b,hb⟩ := hA
    have eb : subspaceMap s h b=z := (mem_filter.mp hb).2
    refine (card_le_card_of_injOn (fun x : K => x+b) (t := zeros s h) ?_ ?_).trans (kernel_card s h)
    · intro x hx
      have ex : subspaceMap s h x=z := (mem_filter.mp hx).2
      exact (mem_zeros _ _ _).mpr (by rw [map_additive,ex,eb,CharTwo.add_self_eq_zero])
    · intro x _ y _ eq
      exact add_right_cancel eq
  · rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    exact Nat.zero_le _

theorem exceptional_value (s : ℕ) (h : Fin s → K) (a : K)
    (reg : numerator (s+1) (Fin.cons a h)≠0)
    (zero : cubeSum (fun y : K => y⁻¹) (s+1) (Fin.cons a h) 0=0) :
    subspaceMap s h a=numerator s h/cubeSum (fun y : K => y⁻¹) s h 0 := by
  simp only [numerator,Fin.tail_cons,Fin.cons_zero] at reg
  simp only [cubeSum,Fin.tail_cons,Fin.cons_zero,zero_add] at zero
  have nz := right_ne_zero_of_mul reg
  rw [reciprocal_off_kernel s h a nz,add_eq_zero_iff_eq_neg,CharTwo.neg_eq] at zero
  have u := (eq_div_iff nz).mp zero
  have v : cubeSum (fun y : K => y⁻¹) s h 0≠0 := zero.trans_ne (div_ne_zero (left_ne_zero_of_mul reg) nz)
  exact (eq_div_iff v).mpr (by rw [mul_comm];exact u)

theorem exceptional_choices (s : ℕ) (h : Fin s → K) :
    (univ.filter (fun a => numerator (s+1) (Fin.cons a h)≠0 ∧
      cubeSum (fun y : K => y⁻¹) (s+1) (Fin.cons a h) 0=0)).card ≤ 2^s := by
  classical
  refine (card_le_card (t := univ.filter (fun a => subspaceMap s h a=
    numerator s h/cubeSum (fun y : K => y⁻¹) s h 0)) ?_).trans (fibre_size _ _ _)
  intro a ha
  obtain ⟨r,z⟩ := (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,exceptional_value _ _ _ r z⟩

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.fibre_size
#print axioms Green51ReciprocalCubes.exceptional_value
#print axioms Green51ReciprocalCubes.exceptional_choices
