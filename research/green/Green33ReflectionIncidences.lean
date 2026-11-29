import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Second-moment incidence counting for growing sets of reflection centers. -/
namespace Green33PolynomialReflection
open Finset

/-- The incidence form of Corrádi's intersection bound, allowing unequal block sizes. -/
theorem incidence_sq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (C : Finset β) (P : β→Finset α) (D : ℕ)
    (inside : ∀ s∈C,P s⊆U) (inter : ∀ s∈C,∀ t∈C,s≠t → (P s∩P t).card≤D) :
    (∑ s∈C,(P s).card)^2 ≤ U.card*((∑ s∈C,(P s).card)+C.card^2*D) := by
  let w (s : β) (x : α) : ℕ := if x∈P s then 1 else 0
  let m (x : α) := ∑ s∈C,w s x
  have sums (s) (hs : s∈C) : (∑ x∈U,w s x)=(P s).card := by
    have eq : U.filter (·∈P s)=P s := by ext x; simp only [mem_filter]; exact and_iff_right_of_imp fun h => inside s hs h
    simp only [w,←sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have overlap (s t) (hs : s∈C) :
      (∑ x∈U,w s x*w t x)=(P s∩P t).card := by
    have pt (x) : w s x*w t x=(if x∈P s∩P t then 1 else 0) := by
      by_cases h : x∈P s <;> by_cases j : x∈P t <;> simp [w,h,j]
    have eq : U.filter (·∈P s∩P t)=P s∩P t := by
      ext x
      simp only [mem_filter]
      exact and_iff_right_of_imp fun h => inside s hs (mem_inter.mp h).1
    simp only [pt,←sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have mass : (∑ x∈U,m x)=∑ s∈C,(P s).card := by
    dsimp only [m]; rw [sum_comm]; exact sum_congr rfl sums
  have sq : (∑ x∈U,(m x)^2)=∑ s∈C,∑ t∈C,(P s∩P t).card := by
    simp only [m,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    rw [sum_comm]
    exact sum_congr rfl (fun t _ => by simpa only [Nat.mul_comm] using overlap s t hs)
  have cap (s) (hs:s∈C) : (∑ t∈C,(P s∩P t).card)≤(P s).card+C.card*D := by
    calc
      _ ≤ ∑ t∈C, ((if s=t then (P s).card else 0)+D) := by
        apply sum_le_sum
        intro t ht
        by_cases eq:s=t
        · subst t; simp
        · simpa [eq] using inter s hs t ht eq
      _ = _ := by simp [sum_add_distrib,hs]
  have b := sq_sum_le_card_mul_sum_sq (s:=U) (f:=m)
  rw [mass,sq] at b
  apply b.trans (Nat.mul_le_mul_left _ ?_)
  simpa [sum_add_distrib,pow_two,Nat.mul_assoc] using sum_le_sum cap

#print axioms incidence_sq
end Green33PolynomialReflection
