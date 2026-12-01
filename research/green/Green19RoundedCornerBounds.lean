import Green19AggregateCornerCount
import Green19BalancedHoleFibres
import Green19AlignedHoleCosets

/-! Exact rounded lower bound, including the part lost to each imbalance or open wedge. -/

open Finset Green19FiniteWedgeCounts Green19AllDirectionCollisions Green19AggregateCornerCount
open Green19BalancedHoleFibres Green19TripartiteHoleClosure

namespace Green19RoundedCornerBounds

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def lower (n m k r : ℤ) : ℤ := (n-1)*(n^2-3*m)+2*(n*k*(k-1)+2*r*k)

noncomputable def imbalance (B : G → G → Prop) (k : ℤ) : ℤ :=
  (∑ x,slack k (row B x))+(∑ y,slack k (col B y))+(∑ z,slack k (diag B z))

omit [DecidableEq G] in
theorem imbalance_nonneg (B : G → G → Prop) (k : ℤ) : 0 ≤ imbalance B k := by
  unfold imbalance
  exact add_nonneg (add_nonneg (sum_nonneg fun _ _ => slack_nonneg _ _) (sum_nonneg fun _ _ => slack_nonneg _ _))
    (sum_nonneg fun _ _ => slack_nonneg _ _)

def Balanced (B : G → G → Prop) (k : ℤ) : Prop :=
  (∀ x, row B x=k ∨ row B x=k+1) ∧ (∀ y, col B y=k ∨ col B y=k+1) ∧
    (∀ z, diag B z=k ∨ diag B z=k+1)

omit [DecidableEq G] in
theorem imbalance_zero (B : G → G → Prop) (k : ℤ) : imbalance B k=0 ↔ Balanced B k := by
  unfold imbalance Balanced
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sum_nonneg fun _ _ => slack_nonneg _ _)
    (sum_nonneg fun _ _ => slack_nonneg _ _)) (sum_nonneg fun _ _ => slack_nonneg _ _),
    add_eq_zero_iff_of_nonneg (sum_nonneg fun _ _ => slack_nonneg _ _) (sum_nonneg fun _ _ => slack_nonneg _ _)]
  simp only [balanced_iff,and_assoc]

theorem profile (A : Finset (G × G)) (k r : ℤ)
    (hr : size (hole A)=Fintype.card G*k+r) :
    3*(count A - lower (Fintype.card G) (size (hole A)) k r) =
      2*imbalance (hole A) k + bad (hole A) := by
  let B := hole A
  have u := sum_identity (row B) k r hr
  have v := sum_identity (col B) k r ((col_total B).trans hr)
  have w := sum_identity (diag B) k r ((diag_total B).trans hr)
  have h := exact_identity B
  rw [u,v,w] at h
  rw [show allCorners B=count A+A.card from nonzero_directions A] at h
  have sz : size B=(Fintype.card G:ℤ)^2-A.card := size_holes A
  change 3*(count A-lower _ (size B) k r)=2*imbalance B k+bad B
  unfold lower imbalance
  linarith only [h,hr,sz]

theorem bound (A : Finset (G × G)) (k r : ℤ)
    (hr : size (hole A)=Fintype.card G*k+r) :
    lower (Fintype.card G) (size (hole A)) k r≤count A := by
  linarith only [profile A k r hr,imbalance_nonneg (hole A) k,bad_nonneg (hole A)]

theorem equality (A : Finset (G × G)) (k r : ℤ)
    (hr : size (hole A)=Fintype.card G*k+r) :
    count A=lower (Fintype.card G) (size (hole A)) k r ↔ Balanced (hole A) k ∧ Closed (hole A) := by
  rw [← imbalance_zero,← bad_zero_iff]
  have p := profile A k r hr
  have im := imbalance_nonneg (hole A) k
  have ba := bad_nonneg (hole A)
  constructor
  · intro eq
    rw [eq,sub_self,mul_zero] at p
    constructor <;> linarith
  · rintro ⟨i,b⟩
    linarith

end Green19RoundedCornerBounds
