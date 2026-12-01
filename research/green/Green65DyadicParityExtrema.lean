import Green65DyadicIndependence
import Green65DyadicResidueComparison

/-! The unrestricted extremum always has a mixed-parity witness. Sets in one
parity class attain it in exactly two of the four exponent classes. -/

open Finset Green65DyadicFreedom Green65DyadicSquareLifts Green65ModularDigitProduct
  Green65DyadicIndependence Green65DyadicResidueComparison

namespace Green65DyadicParityExtrema

def OneParity (S : Finset ℕ) : Prop := ∃ p : ℕ, ∀ x ∈ S, x%2=p

theorem positive (n : ℕ) : 0 < value n := by
  have hr := Nat.mod_lt n (by decide : 0<4)
  unfold value
  apply Nat.mul_pos (by positivity)
  interval_cases h : n%4 <;> decide

theorem parity_extremum (n : ℕ) :
    (∀ S ⊆ range (2^(n+4)), Free (n+4) S → OneParity S → S.card ≤ 2*value (n+2)) ∧
    ∃ S ⊆ range (2^(n+4)), Free (n+4) S ∧ OneParity S ∧ S.card=2*value (n+2) := by
  refine ⟨fun S bd fr ⟨p,hp⟩ => one_parity_bound (exact_value _) bd fr p hp,?_⟩
  obtain ⟨A,bd,fr,hc⟩ := (exact_value (n+2)).attained
  let D : Finset ℕ := {0,2}
  have hr : D ⊆ range (2^2) := by decide
  have hf : Free 2 D := by decide
  refine ⟨append (2^2) D A,append_range (n:=n+2) (k:=2) hr bd,
    append_free (n:=n+2) (k:=2) hr hf fr (fun r x y => (strip (n+2) r x y).1),⟨0,?_⟩,?_⟩
  · intro t ht
    obtain ⟨⟨r,x⟩,hv,rfl⟩ := mem_image.mp ht
    have v := (mem_product.mp hv).1
    change r ∈ ({0,2} : Finset ℕ) at v
    simp only [mem_insert,mem_singleton] at v
    rcases v with rfl|rfl <;> dsimp <;> omega
  · rw [append_card hr,hc]
    rfl

theorem mixed_maximizer (n : ℕ) : ∃ S ⊆ range (2^(n+4)),
    Free (n+4) S ∧ ¬ OneParity S ∧ S.card=value (n+4) := by
  obtain ⟨A,bd,fr,hc⟩ := (exact_value n).attained
  obtain ⟨a,ha⟩ := card_pos.mp (hc ▸ positive n : 0<A.card)
  refine ⟨lift A,lift_range bd,lift_free fr,?_,by rw [lift_card,hc,period]⟩
  rintro ⟨p,hp⟩
  have f (r : ℕ) (hr : r∈digits) : (16*a+r)%2=p :=
    hp _ (mem_image_of_mem (fun v : ℕ × ℕ => 16*v.2+v.1) (show (r,a) ∈ digits ×ˢ A from mem_product.mpr ⟨hr,ha⟩))
  have ev := f 0 (by decide)
  have od := f 5 (by decide)
  omega

theorem tie (n : ℕ) : 2*value (n+2)=value (n+4) ↔ n%4=1 ∨ n%4=2 := by
  rw [period]
  unfold value
  have hr := Nat.mod_lt n (by decide : 0<4)
  have hp : 0 < 6^(n/4) := by positivity
  interval_cases h : n%4 <;>
    first
    | (rw [show (n+2)/4=n/4 by omega, show (n+2)%4=2 by omega]; simp [initial]; omega)
    | (rw [show (n+2)/4=n/4 by omega, show (n+2)%4=3 by omega]; simp [initial]; omega)
    | (rw [show (n+2)/4=n/4+1 by omega, show (n+2)%4=0 by omega]; simp [initial,pow_succ]; omega)
    | (rw [show (n+2)/4=n/4+1 by omega, show (n+2)%4=1 by omega]; simp [initial,pow_succ]; omega)

theorem parity_maximizer_iff (n : ℕ) :
    (∃ S ⊆ range (2^(n+4)), Free (n+4) S ∧ OneParity S ∧ S.card=value (n+4)) ↔
    n%4=1 ∨ n%4=2 := by
  obtain ⟨upper,A,bd,fr,mono,hc⟩ := parity_extremum n
  rw [← tie]
  constructor
  · rintro ⟨S,bs,fs,ms,cs⟩
    exact le_antisymm (hc ▸ (exact_value _).upper A bd fr) (cs ▸ upper S bs fs ms)
  · intro eq
    exact ⟨A,bd,fr,mono,hc.trans eq⟩

theorem modular_independence (n : ℕ) :
    (∀ S : Finset (ZMod (2^n)), ResidueFree S → S.card ≤ value n) ∧
    ∃ S : Finset (ZMod (2^n)), ResidueFree S ∧ S.card=value n :=
  residue_extremum (exact_value n)

open scoped Pointwise in
theorem interval_witness (n : ℕ) : ∃ B : Finset ℤ,
    B ⊆ Icc 1 (2^n : ℤ) ∧ B.card=value n ∧ ∀ d ∈ B-B, ¬ Green65.IsNonzeroSquare d :=
  integer_witness (exact_value n)

end Green65DyadicParityExtrema
