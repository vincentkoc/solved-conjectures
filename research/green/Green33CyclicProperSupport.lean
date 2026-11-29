import Green33OptimalProfileRows
import Green33DifferenceRowObstruction

/-! A cyclic quotient cannot attain the support-size estimate if at least two
classes occur and at least two classes are omitted.  The inverse-multiplier
obstruction for cyclic difference sets is classical (Johnsen, Corollary 3.7). -/
namespace Green33SupportProfile
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Two-level rows with one full row force at least two distinct nonzero
elements of order two for a support of intermediate size. -/
theorem distinct_involutions (S : Finset G) (c : G) (L : ℕ)
    (center : (reflectedRow S c).card=S.card)
    (off : ∀ z,z≠c → (reflectedRow S z).card=L) (two : 2≤S.card)
    (missing : S.card<Fintype.card G-1) :
    ∃ h j:G,h≠0 ∧ j≠0 ∧ h≠j ∧ h+h=0 ∧ j+j=0 := by
  by_contra absent
  have even : L%2=0 := by
    by_contra no
    exact (Nat.not_le_of_gt missing) (odd_rows_cover_doubles S c L (by omega) off)
  have zero_diff (x y:G) (e:y+y=x+x) : (y-x)+(y-x)=0 := by
    calc
      _ = (y+y)-(x+x) := by abel
      _ = _ := by rw [e,sub_self]
  by_cases ex : ∃ h:G,h≠0 ∧ h+h=0
  · obtain ⟨h,hn,hh⟩:=ex
    have kernel (x y:G) (e:y+y=x+x) : y=x ∨ y=x+h := by
      by_cases same:y=x
      · exact Or.inl same
      · have ne:y-x≠0 := sub_ne_zero.mpr same
        have eq:y-x=h := by
          by_contra bad
          exact absent ⟨y-x,h,ne,hn,bad,zero_diff x y e,hh⟩
        exact Or.inr (by simpa [add_comm] using (sub_eq_iff_eq_add.mp eq))
    have near:=size_from_period S c L h hn hh kernel center even off
    have counts:=off_row_count S c L center off
    have mult:=Nat.mul_le_mul_left (Fintype.card G-1) (show S.card-1≤L by omega)
    have sm:=Nat.mul_lt_mul_of_pos_right missing (show 0<S.card-1 by omega)
    have fact:S.card-1+1=S.card := by omega
    nlinarith only [sm,mult,counts,congrArg (fun a:ℕ=>S.card*a) fact]
  · have inj (x y:G) (e:y+y=x+x) : y=x := by
      by_contra bad
      exact ex ⟨y-x,sub_ne_zero.mpr bad,zero_diff x y e⟩
    have fixed (x:G) (hx:x∈S) : x+x=c := isolated_double S c L even off x hx
      (fun y _ e=>inj x y e)
    have small : S.card≤1 := card_le_one.mpr (fun x hx y hy=>
      inj y x ((fixed x hx).trans (fixed y hy).symm))
    omega

private theorem unique_cyclic_involution (M : ℕ+) (h : ZMod M) (ne : h≠0) (zero : h+h=0) :
    h.val+h.val=M := by
  by_cases lt : h.val+h.val<M
  · have e:=ZMod.val_add_of_lt lt
    rw [zero,ZMod.val_zero] at e
    have val : h.val=0 := by omega
    exact (ne (ZMod.val_injective M (by simpa using val))).elim
  · have e:=ZMod.val_add_val_of_le (Nat.le_of_not_gt lt)
    simpa [zero] using e

theorem cyclic_strict_floor (M : ℕ+) (S : Finset (ZMod M)) (w : ZMod M→ℝ) (t : ℝ)
    (positive : 0<t) (onS : ∀ x∉S,w x=0) (floor : ∀ z,t≤row w z)
    (two : 2≤S.card) (missing : S.card<M.val-1) :
    (S.card:ℝ)*((M:ℝ)-1)*t < ((S.card:ℝ)-1)*(∑ x,w x)^2 := by
  have m : S.card<Fintype.card (ZMod M)-1 := by simpa only [ZMod.card] using missing
  have : Nontrivial (ZMod M) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply lt_of_le_of_ne (by simpa only [ZMod.card] using support_floor S w t onS floor)
  intro eq
  obtain ⟨c,L,center,off⟩:=optimal_rows S w t positive onS (by omega) floor (by simpa only [ZMod.card] using eq)
  obtain ⟨h,j,hn,jn,ne,hh,jj⟩:=distinct_involutions S c L center off two m
  have a:=unique_cyclic_involution M h hn hh
  have b:=unique_cyclic_involution M j jn jj
  exact ne (ZMod.val_injective M (by omega))

#print axioms distinct_involutions
#print axioms cyclic_strict_floor
end Green33SupportProfile
