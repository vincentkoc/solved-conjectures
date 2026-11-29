import Green33ForcedLiftFibers

/-! Permutations of uniquely represented quotient pairs give a lower bound
for ordinary lifts. The cycles can have odd length. -/
namespace Green33ForcedCycles
open Finset Green33ForcedLift
open scoped Pointwise
variable {G H I : Type*} [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [Fintype H] [Fintype I] [DecidableEq G] [DecidableEq H]

theorem cycle_cost (π : G →+ H) (A : Finset G) (S : Finset H)
    (label : I → H) (inj : Function.Injective label) (next : Equiv.Perm I)
    (rows : ∀ i, forced S (label i) (label (next i)))
    (n : ℕ) (uniform : ∀ z, n ≤ (part π univ z).card)
    (support : ∀ a∈A, π a∈S) (full : A+A=univ) :
    (Fintype.card I:ℝ)*Real.sqrt n ≤ A.card := by
  classical
  let f (i : I) : ℝ := (part π A (label i)).card
  have covered : missing A=∅ := by simp [missing,full]
  have edge (i : I) : 2*Real.sqrt n ≤ f i+f (next i) := by
    have cap := (uniform _).trans (forced_row π A S support _ _ (rows i))
    simp only [covered,part,filter_empty,card_empty,zero_add] at cap
    have product : (n:ℝ) ≤ f i*f (next i) := by
      dsimp only [f,part]
      exact_mod_cast cap
    have fa : 0≤f i := Nat.cast_nonneg _
    have fb : 0≤f (next i) := Nat.cast_nonneg _
    by_contra! small
    have h := mul_self_lt_mul_self (add_nonneg fa fb) small
    nlinarith only [h,product,sq_nonneg (f i-f (next i)),Real.sq_sqrt (Nat.cast_nonneg n)]
  have total := sum_le_sum (s:=univ) (fun i _=>edge i)
  rw [sum_add_distrib,Equiv.sum_comp next f] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  have budget : ∑ i,f i ≤ A.card := by
    dsimp only [f]
    exact_mod_cast part_subsum π A label inj
  nlinarith only [total,budget]

#print axioms cycle_cost
end Green33ForcedCycles
