import Green65DyadicSquareLifts

/-! Counting the quotients in each occupied low-digit fiber. -/

open Finset Green65DyadicFreedom Green65DyadicSquareLifts

namespace Green65ModularFibres

def quotients (A : Finset ℕ) (b r : ℕ) : Finset ℕ :=
  (A.filter (fun x => x%b=r)).image (fun x => x/b)

theorem restore {A : Finset ℕ} {b r q : ℕ} (hq : q ∈ quotients A b r) : b*q+r ∈ A := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨mem,res⟩ := mem_filter.mp hx
  rw [← res,Nat.add_comm,Nat.mod_add_div]
  exact mem

theorem card_quotients (A : Finset ℕ) (b r : ℕ) :
    (quotients A b r).card=(A.filter (fun x => x%b=r)).card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  exact (Nat.mod_add_div x b).symm.trans ((congrArg₂ Nat.add (h₁.trans h₂.symm) (congrArg (b*·) eq)).trans (Nat.mod_add_div y b))

theorem restricted {n m b c : ℕ} (bpos : 0 < b) (height : 2^n=b*2^m)
    (strip_hit : ∀ r x y, Hit m x y → Hit n (b*x+r) (b*y+r))
    (up : ∀ S ⊆ range (2^m), Free m S → S.card ≤ c)
    {A : Finset ℕ} (bounded : A ⊆ range (2^n)) (free : Free n A) (r : ℕ) :
    (A.filter (fun x => x%b=r)).card ≤ c := by
  rw [← card_quotients]
  apply up
  · intro q hq
    have h := mem_range.mp (bounded (restore hq))
    rw [height] at h
    exact mem_range.mpr (by nlinarith only [h,Nat.zero_le r,bpos])
  · intro x hx y hy hxy hh
    apply free _ (restore hx) _ (restore hy) _ (strip_hit r x y hh)
    intro eq
    exact hxy (Nat.eq_of_mul_eq_mul_left bpos (Nat.add_right_cancel eq))

theorem count {b c : ℕ} (A R : Finset ℕ) (covered : ∀ x ∈ A, x%b∈R)
    (cap : ∀ r, (A.filter (fun x => x%b=r)).card ≤ c) : A.card ≤ R.card*c := by
  calc
    A.card = ∑ r ∈ R,(A.filter (fun x => x%b=r)).card := card_eq_sum_card_fiberwise (f:=fun x => x%b) covered
    _ ≤ ∑ _r ∈ R,c := sum_le_sum (fun _ _ => cap _)
    _ = _ := by simp

theorem four_cap {n c : ℕ} (ex : Extremal (n+2) c) {A : Finset ℕ} (bd : A ⊆ range (2^(n+4)))
    (fr : Free (n+4) A) (r : ℕ) : (A.filter (fun x => x%4=r)).card ≤ c := by
  exact restricted (by decide : 0 < 4) (show 2^(n+4)=4*2^(n+2) by ring)
    (fun a x y => (strip (n+2) a x y).2) ex.upper bd fr r

theorem sixteen_cap {n c : ℕ} (ex : Extremal n c) {A : Finset ℕ} (bd : A ⊆ range (2^(n+4)))
    (fr : Free (n+4) A) (r : ℕ) : (A.filter (fun x => x%16=r)).card ≤ c := by
  exact restricted (by decide : 0 < 16) (show 2^(n+4)=16*2^n by ring)
    (fun a x y => (strip_sixteen n a x y).2) ex.upper bd fr r

end Green65ModularFibres
