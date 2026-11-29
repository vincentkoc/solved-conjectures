import Green33ForcedPairMatching

/-! At the forced matching bound, even the individual fiber sizes are fixed
to first order. The sum below counts both endpoints of each selected row. -/
namespace Green33ForcedLift
open Finset
open scoped Classical Pointwise

theorem pair_deviation {n a b k : ℝ} (np : 0≤n) (ap : 0≤a) (bp : 0≤b)
    (cap : n≤a*b) (budget : a+b≤k) :
    (a-Real.sqrt n)^2+(b-Real.sqrt n)^2≤k*(a+b-2*Real.sqrt n) := by
  have sumLarge : 2*Real.sqrt n≤a+b := by
    by_contra! lt
    have sq := mul_self_lt_mul_self (add_nonneg ap bp) lt
    nlinarith only [sq,cap,sq_nonneg (a-b),Real.sq_sqrt np]
  have h := mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr sumLarge)
  nlinarith only [h,cap,Real.sq_sqrt np]

theorem matching_stability {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] [Fintype ι]
    (π : G →+ H) (onto : Function.Surjective π) (A : Finset G) (S : Finset H) (E : Pairing S ι)
    (full : A+A=univ) (support : ∀ a∈A, π a∈S) :
    (∑ i : ι, ((((part π A (E.left i)).card:ℝ)-Real.sqrt ((part π univ 0).card:ℝ))^2+
      (((part π A (E.right i)).card:ℝ)-Real.sqrt ((part π univ 0).card:ℝ))^2)) ≤
      A.card*((A.card:ℝ)-2*(Fintype.card ι:ℝ)*Real.sqrt ((part π univ 0).card:ℝ)) := by
  let n : ℝ := (part π univ 0).card
  let mass (i : ι) : ℝ := (part π A (E.left i)).card+(part π A (E.right i)).card
  have budget : (∑ i,mass i) ≤ A.card := by dsimp only [mass];exact_mod_cast endpoint_budget π A E
  have noHoles : missing A=∅ := by simp [missing,full]
  have each (i : ι) :
      (((part π A (E.left i)).card:ℝ)-Real.sqrt n)^2+(((part π A (E.right i)).card:ℝ)-Real.sqrt n)^2 ≤
        (A.card:ℝ)*(mass i-2*Real.sqrt n) := by
    have row := forced_row π A S support (E.left i) (E.right i) (E.unique i)
    rw [full_fiber π onto,noHoles] at row
    have z : part π ∅ (E.left i+E.right i)=∅ := by simp [part]
    rw [z,card_empty,zero_add] at row
    have sumBound : mass i ≤ A.card :=
      (single_le_sum (fun j _ => (show 0 ≤ mass j by dsimp only [mass]; positivity)) (mem_univ i)).trans budget
    exact pair_deviation (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by dsimp only [n]; exact_mod_cast row) sumBound
  have combined := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [←mul_sum,sum_sub_distrib] at combined
  simp only [sum_const,card_univ,nsmul_eq_mul] at combined
  calc
    _ ≤ _ := combined
    _ ≤ (A.card:ℝ)*(A.card-(Fintype.card ι:ℝ)*(2*Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right budget _) (Nat.cast_nonneg _)
    _ = _ := by ring

#print axioms pair_deviation
#print axioms matching_stability
end Green33ForcedLift
