import Green51InverseSubspaceCounts

/-! # Counting the regular direction tuples -/

open scoped Pointwise

open Finset
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

theorem separate_translate (s : ℕ) (h : Fin s → K) (a : K) (ha : subspaceMap s h a≠0) :
    Disjoint (zeros s h) ((zeros s h).image (fun x => x+a)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hit
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hit
  have eq := (mem_zeros _ _ _).mp hx
  rw [map_additive,(mem_zeros _ _ _).mp hy,zero_add] at eq
  exact ha eq

theorem regular_kernel_card (s : ℕ) (h : Fin s → K) (reg : numerator s h≠0) :
    (zeros s h).card=2^s := by
  induction s with
  | zero =>
    have eq : zeros 0 h = {0} := by
      ext x
      rw [mem_zeros,mem_singleton]
      rfl
    simp [eq]
  | succ s ih =>
    change numerator s (Fin.tail h)*subspaceMap s (Fin.tail h) (h 0)≠0 at reg
    rw [extend_zeros,card_union_of_disjoint (separate_translate _ _ _ (right_ne_zero_of_mul reg)),
      card_image_of_injective _ (fun x y e => add_right_cancel e),
      ih _ (left_ne_zero_of_mul reg),pow_succ]
    omega

theorem sum_directions {β : Type*} [AddCommMonoid β] (s : ℕ) (g : (Fin (s+1) → K) → β) :
    (∑ h,g h)=∑ h : Fin s → K, ∑ a : K, g (Fin.cons a h) := by
  classical
  rw [←(Fin.consEquiv (fun _ : Fin (s+1) => K)).sum_comp g,Fintype.sum_prod_type,sum_comm]
  rfl

noncomputable def regularCount (K : Type*) [Field K] [Fintype K] (s : ℕ) : ℕ :=
  ∑ h : Fin s → K, if numerator s h≠0 then 1 else 0

theorem regular_next (s : ℕ) :
    regularCount K (s+1)=regularCount K s*(Fintype.card K-2^s) := by
  classical
  unfold regularCount
  rw [sum_directions,Finset.sum_mul]
  apply sum_congr rfl
  intro h _
  simp only [numerator,Fin.tail_cons,Fin.cons_zero]
  by_cases reg : numerator s h=0
  · simp [reg]
  · simp only [mul_ne_zero_iff,ne_eq,reg,not_false_eq_true,true_and,if_true,one_mul]
    rw [Finset.sum_boole]
    have all := Finset.card_filter_add_card_filter_not (s := (univ : Finset K))
      (fun x => subspaceMap s h x=0)
    have pos := regular_kernel_card s h reg
    change (univ.filter (fun x => subspaceMap s h x=0)).card=_ at pos
    rw [pos,card_univ] at all
    change (univ.filter (fun x => subspaceMap s h x≠0)).card=Fintype.card K-2^s
    exact Nat.eq_sub_of_add_eq (by simpa [add_comm] using all)

theorem regular_product (s : ℕ) :
    regularCount K s=∏ j ∈ range s,(Fintype.card K-2^j) := by
  induction s with
  | zero => simp [regularCount,numerator]
  | succ s ih => rw [regular_next,ih,prod_range_succ]

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.separate_translate
#print axioms Green51ReciprocalCubes.regular_kernel_card
#print axioms Green51ReciprocalCubes.sum_directions
#print axioms Green51ReciprocalCubes.regular_next
#print axioms Green51ReciprocalCubes.regular_product
