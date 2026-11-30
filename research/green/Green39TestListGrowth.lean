import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! # Cardinalities along sums of nonempty test sets, including prime saturation -/

open Finset
open scoped Classical Pointwise

namespace Green39TestListGrowth

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sum_nonempty (Ss : List (Finset G)) (pos : ∀ S∈Ss,S.Nonempty) : Ss.sum.Nonempty := by
  induction Ss with
  | nil => simp
  | cons S Ss ih => exact (pos S (by simp)).add (ih (fun X hx => pos X (by simp [hx])))

theorem member_bound (T : Finset G) (Ss : List (Finset G)) (pos : ∀ S∈Ss,S.Nonempty)
    (X : Finset G) (member : X∈Ss) : (T+X).card ≤ (T+Ss.sum).card := by
  induction Ss with
  | nil => simp at member
  | cons S Ss ih =>
    have tail : ∀ Y∈Ss,Y.Nonempty := fun Y hy => pos Y (by simp [hy])
    rcases List.mem_cons.mp member with eq|ht
    · subst X
      simpa [add_assoc] using card_le_card_add_right (s:=T+S) (sum_nonempty Ss tail)
    · have more := card_le_card_add_right (s:=T+Ss.sum) (pos S (by simp))
      apply (ih tail ht).trans
      simpa only [List.sum_cons,add_assoc,add_comm Ss.sum S] using more

theorem prime_growth {p k : ℕ} (prime : p.Prime) [NeZero p] (kp : 0<k)
    (T : Finset (ZMod p)) (ne : T.Nonempty) (Ss : List (Finset (ZMod p)))
    (sizes : ∀ S∈Ss,k ≤ S.card) :
    min p (T.card+Ss.length*(k-1)) ≤ (T+Ss.sum).card := by
  induction Ss generalizing T with
  | nil => simp
  | cons S Ss ih =>
    have ks := sizes S (by simp)
    have ns := card_pos.mp (kp.trans_le ks)
    have first := ZMod.cauchy_davenport prime ne ns
    have rest := ih (T+S) (ne.add ns) (fun X hx => sizes X (by simp [hx]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul,←add_assoc] at *
    apply le_trans _ rest
    apply le_min (min_le_left ..)
    by_cases sat : p ≤ T.card+S.card-1
    · have pp : p ≤ (T+S).card := (by simpa [min_eq_left sat] using first)
      exact (min_le_left ..).trans (by omega)
    · have growth : T.card+S.card-1 ≤ (T+S).card := by simpa [min_eq_right (le_of_not_ge sat)] using first
      exact (min_le_right ..).trans (by omega)

#print axioms sum_nonempty
#print axioms member_bound
#print axioms prime_growth

end Green39TestListGrowth
