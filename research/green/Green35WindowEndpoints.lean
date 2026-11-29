import Green35WindowProfile

/-! Equivalence with the finite family of inclusive integer endpoint pairs in the published relaxation. -/
namespace Green35Window
open Finset

/-- It suffices to test the `n(2n−1)` nonempty windows with both endpoints
among the `2n−1` possible sum labels. The denominator is `b-a+2`. -/
theorem windowCap_iff_finite {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    WindowCap p M ↔ ∀ a b : Fin (2*n-1), a ≤ b →
      (n:ℝ) * windowMass p ((a.val:ℤ)-1) (b.val+1-a.val) ≤
        ((b.val:ℝ)-a.val+2)*M := by
  constructor
  · intro cap a b hab
    have le : a.val ≤ b.val+1 := by change a.val ≤ b.val at hab;omega
    have v := cap ((a.val:ℤ)-1) (b.val+1-a.val)
    push_cast [Nat.cast_sub le] at v
    convert v using 1
    ring
  · intro finite l h
    let lo := max (l+1) 0
    let hi := min (l+h) (2*(n:ℤ)-2)
    have lo0 : 0 ≤ lo := le_max_right _ _
    have hil : hi ≤ l+h := min_le_left _ _
    have hin : hi ≤ 2*(n:ℤ)-2 := min_le_right _ _
    have llo : l+1 ≤ lo := le_max_left _ _
    have sum_bounds (i j : Fin n) :
        0 ≤ (i.val:ℤ)+j.val ∧ (i.val:ℤ)+j.val ≤ 2*(n:ℤ)-2 := by
      have := i.isLt; have := j.isLt; omega
    by_cases empty : hi < lo
    · have z : windowMass p l h = 0 := by
        unfold windowMass
        apply sum_eq_zero
        intro i _
        apply sum_eq_zero
        intro j _
        rw [if_neg]
        rintro ⟨lb,ub⟩
        have b := sum_bounds i j
        dsimp [lo,hi] at empty
        omega
      rw [z,mul_zero];positivity
    · let a : Fin (2*n-1) := ⟨lo.toNat,by omega⟩
      let b : Fin (2*n-1) := ⟨hi.toNat,by omega⟩
      have hA : (a.val:ℤ) = lo := Int.toNat_of_nonneg lo0
      have hB : (b.val:ℤ) = hi := Int.toNat_of_nonneg (by omega)
      have ab : a.val ≤ b.val := by omega
      have width : ((b.val+1-a.val:ℕ):ℤ) = hi+1-lo := by omega
      have eq : windowMass p l h = windowMass p ((a.val:ℤ)-1) (b.val+1-a.val) := by
        unfold windowMass
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        have s := sum_bounds i j
        congr 1
        apply propext
        rw [hA,width]
        dsimp [lo,hi]
        omega
      rw [eq]
      apply (finite a b ab).trans
      apply mul_le_mul_of_nonneg_right _ hM
      have len : (b.val:ℤ)-a.val+2 ≤ (h:ℤ)+1 := by omega
      exact_mod_cast len

#print axioms windowCap_iff_finite
end Green35Window
