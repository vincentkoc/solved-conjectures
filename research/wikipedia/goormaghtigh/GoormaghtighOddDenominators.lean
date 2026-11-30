import FormalConjectures.Wikipedia.Goormaghtigh

/-! # Separation of square-root truncations for different odd repunit lengths -/

namespace Goormaghtigh.OddLength

def scale : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*(k+1)*scale k

def oddProduct : ℕ → ℕ
  | 0 => 1
  | k+1 => (2*k+1)*oddProduct k

def numerator (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*(k+1)*x*numerator x k+oddProduct (k+1)

def truncation (x k : ℕ) : ℚ := (numerator x k:ℚ)/scale k

theorem scale_pos (k : ℕ) : 0<scale k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [scale]; positivity

private theorem odd_product (k : ℕ) : Odd (oddProduct k) := by
  induction k with
  | zero => decide
  | succ k ih => exact (show Odd (2*k+1) from ⟨k,rfl⟩).mul ih

theorem numerator_odd (x k : ℕ) : Odd (numerator x k) := by
  cases k with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    obtain ⟨u,hu⟩ := odd_product (k+1)
    refine ⟨(k+1)*x*numerator x k+u,?_⟩
    rw [numerator,hu]; ring

private theorem ratio_even {k l : ℕ} (h : l<k) : ∃ t, scale k=2*t*scale l := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (show l≤k by omega).eq_or_lt with eq|lt
    · subst k; exact ⟨_,rfl⟩
    obtain ⟨t,ht⟩ := ih lt
    exact ⟨2*(k+1)*t,by rw [scale,ht];ring⟩

/-- Truncations from different lengths never coincide, even at different bases. -/
theorem truncation_ne {k l : ℕ} (h : l<k) (x y : ℕ) : truncation x k ≠ truncation y l := by
  intro eq
  obtain ⟨t,rt⟩ := ratio_even h
  have ek : (scale k:ℚ) ≠ 0 := by exact_mod_cast (scale_pos k).ne'
  have el : (scale l:ℚ) ≠ 0 := by exact_mod_cast (scale_pos l).ne'
  have cross : numerator x k*scale l=numerator y l*scale k := by
    exact_mod_cast (div_eq_div_iff ek el).mp eq
  have num : numerator x k=2*(t*numerator y l) := by
    apply Nat.eq_of_mul_eq_mul_right (scale_pos l)
    rw [cross,rt];ring
  obtain ⟨u,hu⟩ := numerator_odd x k
  omega

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.scale_pos
#print axioms Goormaghtigh.OddLength.numerator_odd
#print axioms Goormaghtigh.OddLength.truncation_ne
