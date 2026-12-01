import Green1DyadicSchurWindows

/-! Unique labels and cardinality for the three dyadic towers. -/

open Finset
open Green1DyadicSchurWindows

namespace Green1DyadicTowerEncoding

theorem unique_odd {a b : ℕ} (ha : a%2=1) (hb : b%2=1) (i j : ℕ)
    (h : a*2^i=b*2^j) : i=j ∧ a=b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      have he := even_layer b (Nat.succ_ne_zero j)
      simp only [pow_zero, mul_one] at h
      rw [← h, ha] at he
      contradiction
  | succ i ih =>
    cases j with
    | zero =>
      have he := even_layer a (Nat.succ_ne_zero i)
      simp only [pow_zero, mul_one] at h
      rw [h, hb] at he
      contradiction
    | succ j =>
      simp only [pow_succ, ← Nat.mul_assoc] at h
      obtain ⟨e,ab⟩ := ih j (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) h)
      exact ⟨congrArg Nat.succ e,ab⟩

def value (p : ℕ × Fin 3) : ℕ := (2*p.2.val+1)*2^p.1

theorem value_injective : Function.Injective value := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨hi,hab⟩ := unique_odd (a := 2*a.val+1) (b := 2*b.val+1) (by omega) (by omega) i j h
  have he : a.val = b.val := by omega
  exact Prod.ext hi (Fin.ext he)

def tower (n : ℕ) : Finset ℕ := ((range n) ×ˢ (univ : Finset (Fin 3))).image value

theorem card_tower (n : ℕ) : (tower n).card = 3*n := by
  rw [tower, card_image_of_injective _ value_injective]
  simp [Nat.mul_comm]

theorem mem_tower {x n : ℕ} : x ∈ tower n ↔ ∃ i < n, ∃ t : Fin 3, value (i,t)=x := by
  constructor
  · rintro h
    obtain ⟨⟨i,t⟩,hp,he⟩ := mem_image.mp h
    exact ⟨i,mem_range.mp (mem_product.mp hp).1,t,he⟩
  · rintro ⟨i,hi,t,rfl⟩
    exact mem_image.mpr ⟨(i,t),mem_product.mpr ⟨mem_range.mpr hi,mem_univ _⟩,rfl⟩

end Green1DyadicTowerEncoding
