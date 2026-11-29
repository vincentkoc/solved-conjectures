import Green33ForcedLiftFibers

/-! Disjoint endpoints and distinct forced sum rows give an additive
lower bound on the total number of labels in a quotient lift. -/
namespace Green33ForcedLift
open Finset
open scoped Classical Pointwise
variable {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H] [Fintype ι]

structure Pairing (S : Finset H) (ι : Type*) where
  left : ι → H
  right : ι → H
  endpoints : Function.Injective (Sum.elim left right)
  rows : Function.Injective (fun i => left i+right i)
  unique : ∀ i, forced S (left i) (right i)

theorem row_sqrt_bound {n a b h : ℝ} (np : 0≤n) (ap : 0≤a) (bp : 0≤b)
    (hp : 0≤h) (capacity : n≤h+a*b) : 2*n≤Real.sqrt n*(a+b)+2*h := by
  by_cases large : 2*Real.sqrt n≤a+b
  · nlinarith only [mul_le_mul_of_nonneg_left large (Real.sqrt_nonneg n),Real.sq_sqrt np,hp]
  · have fit := mul_le_mul_of_nonneg_right (le_of_not_ge large) (add_nonneg ap bp)
    nlinarith only [fit,capacity,sq_nonneg (a-b)]

omit [Fintype G] [DecidableEq G] in
theorem endpoint_budget (π : G →+ H) (C : Finset G) {S : Finset H} (E : Pairing S ι) :
    (∑ i, ((part π C (E.left i)).card+(part π C (E.right i)).card)) ≤ C.card := by
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_add_distrib] using
    part_subsum π C (Sum.elim E.left E.right) E.endpoints

theorem matching_bound (π : G →+ H) (onto : Function.Surjective π) (C : Finset G)
    (S : Finset H) (E : Pairing S ι) (support : ∀ a∈C, π a∈S) :
    2*(Fintype.card ι:ℝ)*(part π univ 0).card ≤
      Real.sqrt ((part π univ 0).card:ℝ)*C.card+2*(missing C).card := by
  let n : ℝ := (part π univ 0).card
  let mass (i : ι) : ℝ := (part π C (E.left i)).card+(part π C (E.right i)).card
  let loss (i : ι) : ℝ := (part π (missing C) (E.left i+E.right i)).card
  have localBound (i : ι) : 2*n ≤ Real.sqrt n*mass i+2*loss i := by
    have cap := forced_row π C S support (E.left i) (E.right i) (E.unique i)
    rw [full_fiber π onto] at cap
    apply row_sqrt_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast cap
  have labels : (∑ i, mass i) ≤ C.card := by
    dsimp only [mass]
    exact_mod_cast endpoint_budget π C E
  have gaps : (∑ i, loss i) ≤ (missing C).card := by
    dsimp only [loss]
    exact_mod_cast part_subsum π (missing C) _ E.rows
  have total := sum_le_sum (s:=univ) (fun i _ => localBound i)
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,←mul_sum] at total
  calc
    2*(Fintype.card ι:ℝ)*n = (Fintype.card ι:ℝ)*(2*n) := by ring
    _ ≤ _ := total
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left labels (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left gaps (by norm_num))

/-- Labels outside the prescribed quotient support and missing sums are
both charged once before the forced rows are counted. -/
theorem robust_matching_bound (π : G →+ H) (onto : Function.Surjective π) (A : Finset G)
    (S : Finset H) (E : Pairing S ι) :
    2*(Fintype.card ι:ℝ)*(part π univ 0).card ≤
      Real.sqrt ((part π univ 0).card:ℝ)*(inside π A S).card+
      2*((missing A).card+((A\inside π A S).card:ℝ)*A.card) := by
  let C := inside π A S
  have bound := matching_bound π onto C S E fun a ha => (mem_filter.mp ha).2
  have disc : ((missing C).card:ℝ) ≤ (missing A).card+((A\C).card:ℝ)*A.card := by
    exact_mod_cast discard_bound A C
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left disc (by norm_num : 0≤(2:ℝ))))

#print axioms row_sqrt_bound
#print axioms endpoint_budget
#print axioms matching_bound
#print axioms robust_matching_bound
end Green33ForcedLift
