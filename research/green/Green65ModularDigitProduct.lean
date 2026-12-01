import Green65DyadicSquareLifts

/-! A six-digit alphabet realizes multiplication by six when four more
binary places are made available. -/

open Finset Green65DyadicFreedom Green65DyadicSquareLifts

namespace Green65ModularDigitProduct

def digits : Finset ℕ := {0,2,5,8,10,13}

theorem digit_range : digits ⊆ range 16 := by decide

theorem digit_card : digits.card=6 := by decide

theorem digit_free : Free 4 digits := by decide

def append (b : ℕ) (D A : Finset ℕ) := (D ×ˢ A).image (fun v => b*v.2+v.1)

theorem append_card {b : ℕ} {D : Finset ℕ} (hd : D ⊆ range b) (A : Finset ℕ) :
    (append b D A).card=D.card*A.card := by
  unfold append
  rw [card_image_of_injOn,card_product]
  rintro ⟨r,x⟩ hx ⟨s,y⟩ hy eq
  have hr := mem_range.mp (hd (mem_product.mp hx).1)
  have hs := mem_range.mp (hd (mem_product.mp hy).1)
  change b*x+r=b*y+s at eq
  have modEq := congrArg (·%b) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at modEq
  subst s
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0<b) (Nat.add_right_cancel eq))

theorem append_range {n k : ℕ} {D A : Finset ℕ} (hd : D ⊆ range (2^k))
    (ha : A ⊆ range (2^n)) : append (2^k) D A ⊆ range (2^(n+k)) := by
  intro t ht
  obtain ⟨⟨r,x⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hx⟩ := mem_product.mp hx
  have rb := mem_range.mp (hd hr)
  have xb := mem_range.mp (ha hx)
  apply mem_range.mpr
  dsimp only
  calc
    _ < 2^k*x+2^k := by omega
    _ = 2^k*(x+1) := by ring
    _ ≤ 2^k*2^n := Nat.mul_le_mul_left _ xb
    _ = 2^(n+k) := by ring

theorem append_free {n k : ℕ} {D A : Finset ℕ} (hd : D ⊆ range (2^k))
    (df : Free k D) (af : Free n A)
    (strip_hit : ∀ r x y, Hit (n+k) (2^k*x+r) (2^k*y+r) → Hit n x y) :
    Free (n+k) (append (2^k) D A) := by
  intro t ht v hv ne eq
  obtain ⟨⟨r,x⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨s,y⟩,hy,rfl⟩ := mem_image.mp hv
  obtain ⟨hr,hx⟩ := mem_product.mp hx
  obtain ⟨hs,hy⟩ := mem_product.mp hy
  by_cases same : r=s
  · subst s
    exact af _ hx _ hy (by rintro rfl; exact ne rfl) (strip_hit r x y eq)
  · have h := (hit_mod k (2^k*x+r) (2^k*y+s)).2 (hit_reduce k (n+k) _ _ (by omega) eq)
    simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp (hd hr)),
      Nat.mod_eq_of_lt (mem_range.mp (hd hs))] at h
    exact df _ hr _ hs same h

def lift (A : Finset ℕ) := append 16 digits A

theorem lift_card (A : Finset ℕ) : (lift A).card=6*A.card := by
  rw [lift,append_card digit_range,digit_card]

theorem lift_range {n : ℕ} {A : Finset ℕ} (h : A ⊆ range (2^n)) :
    lift A ⊆ range (2^(n+4)) := append_range (k:=4) digit_range h

theorem lift_free {n : ℕ} {A : Finset ℕ} (h : Free n A) : Free (n+4) (lift A) :=
  append_free (k:=4) digit_range digit_free h (fun r x y => (strip_sixteen n r x y).1)

end Green65ModularDigitProduct
