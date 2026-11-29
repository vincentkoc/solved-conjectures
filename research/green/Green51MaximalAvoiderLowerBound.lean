import Mathlib.Data.Nat.Choose.Bounds
import Green51AffineRankTest
import Green51InsertionMassBound

/-! # A cardinality bound for maximal avoiders in every finite binary space -/

open Finset Green50Downsets Green51TenDimensions
open scoped Classical
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem polynomial_bound {A : Finset G} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) :
    35280*(Fintype.card G-(insertions A).card) ≤
      A.card^7+294*A.card^5+5880*A.card^3+35280*A.card := by
  have a := insertion_bound large safe
  have b (j : ℕ) : j.factorial*A.card.choose j≤A.card^j := by
    rw [←Nat.descFactorial_eq_factorial_mul_choose];exact Nat.descFactorial_le_pow ..
  have a₃ := b 3
  have a₅ := b 5
  have a₇ := b 7
  change 6*A.card.choose 3≤A.card^3 at a₃
  change 120*A.card.choose 5≤A.card^5 at a₅
  change 5040*A.card.choose 7≤A.card^7 at a₇
  omega

theorem maximal_bound {A : Finset G} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p)
    (maximal : ∀B : Finset G,A⊆B → (¬∃p,FlatAt B p) → B=A) :
    35280*Fintype.card G ≤ A.card^7+294*A.card^5+5880*A.card^3+35280*A.card := by
  have emp : insertions A=∅ := by
    apply eq_empty_iff_forall_notMem.mpr;intro x hx
    obtain ⟨out,good⟩ := (mem_filter.mp hx).2
    exact out (maximal _ (subset_insert x A) good ▸ mem_insert_self x A)
  simpa only [emp,card_empty,Nat.sub_zero] using polynomial_bound large safe

end Green51SaturationBounds
#print axioms Green51SaturationBounds.maximal_bound
