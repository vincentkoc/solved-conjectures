import SemimagicCubeLineGaps

/-! Local divisibility of the root-sum discrepancy in a primitive arithmetic progression. -/

set_option pp.fullNames true

namespace MagicSquares.CubeSpacing

private theorem coprime_three {d : ℤ} (h : ¬ (3:ℤ) ∣ d) : IsCoprime d 3 := by
  have lo := Int.emod_nonneg d (by decide : (3:ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 3)
  have hz : d%3 ≠ 0 := fun hz => h (Int.dvd_of_emod_eq_zero hz)
  by_cases eqn : d%3=1
  · exact ⟨1,-(d/3),by omega⟩
  · exact ⟨-1,d/3+1,by omega⟩

private theorem first_divisor {a d A B C : ℤ} (cop : IsCoprime a d)
    (rel : 3*a^2*A+3*a*d*B+d^2*C=0) : d ∣ A := by
  have cancel : IsCoprime d (a^2) := cop.symm.pow_right
  apply cancel.dvd_of_dvd_mul_left
  by_cases divides : (3:ℤ) ∣ d
  · obtain ⟨e,rfl⟩ := divides
    use -(a*B+e*C)
    linarith only [rel]
  · apply (coprime_three divides).dvd_of_dvd_mul_left
    use -(3*a*B+d*C)
    linear_combination rel

private theorem parity_powers : ∀ x : ZMod 2, x^2=x ∧ x^3=x := by decide

/-- For two equal sums of two cubes in a primitive progression the difference of
the sums of the indices is a multiple of twice the common difference. -/
theorem index_pair_divisibility (a d u v w z : ℤ) (cop : IsCoprime a d) (hd : d ≠ 0)
    (hc : (a+d*u)^3+(a+d*v)^3=(a+d*w)^3+(a+d*z)^3) :
    2*d ∣ u+v-(w+z) := by
  let A := u+v-(w+z)
  let B := u^2+v^2-(w^2+z^2)
  let C := u^3+v^3-(w^3+z^3)
  have rel : 3*a^2*A+3*a*d*B+d^2*C=0 := by
    apply (mul_eq_zero.mp (show d*(3*a^2*A+3*a*d*B+d^2*C)=0 by
      dsimp [A,B,C]; linear_combination hc)).resolve_left hd
  obtain ⟨k,hk⟩ := first_divisor cop rel
  have div : 3*a^2*k+3*a*B+d*C=0 := by
    apply (mul_eq_zero.mp (show d*(3*a^2*k+3*a*B+d*C)=0 by
      rw [hk] at rel; linear_combination rel)).resolve_left hd
  have bb : (B:ZMod 2)=(A:ZMod 2) := by
    dsimp [B,A]; push_cast; simp only [(parity_powers _).1]
  have cc : (C:ZMod 2)=(A:ZMod 2) := by
    dsimp [C,A]; push_cast; simp only [(parity_powers _).2]
  have eqn := congrArg (fun n : ℤ => (n:ZMod 2)) div
  have ka := congrArg (fun n : ℤ => (n:ZMod 2)) hk
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_zero,
    Int.cast_ofNat] at eqn ka
  rw [bb,cc,ka] at eqn
  have bits : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
  have zero : (k:ZMod 2)=0 := by
    obtain ⟨s,t,bez⟩ := cop
    have ok := congrArg (fun n : ℤ => (n:ZMod 2)) bez
    simp only [Int.cast_add,Int.cast_mul,Int.cast_one] at ok
    have three : (3:ZMod 2)=1 := by decide
    rcases bits (a:ZMod 2) with p|p <;> rcases bits (d:ZMod 2) with q|q
    all_goals simp [p,q,three] at ok eqn ⊢
    all_goals try assumption
    rcases bits (k:ZMod 2) with h|h
    · exact h
    · rw [h] at eqn
      exact ((by decide : (1:ZMod 2)+1+1 ≠ 0) eqn).elim
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp zero
  use l
  change A=_
  rw [hk,hl]
  ring

/-- The root-sum difference gains a further factor three unless the step contains it. -/
theorem root_pair_divisibility (a d u v w z : ℤ) (cop : IsCoprime a d) (hd : d ≠ 0)
    (hc : (a+d*u)^3+(a+d*v)^3=(a+d*w)^3+(a+d*z)^3) :
    (if (3:ℤ) ∣ d then 2 else 6)*d^2 ∣
      (a+d*u)+(a+d*v)-((a+d*w)+(a+d*z)) := by
  obtain ⟨k,hk⟩ := index_pair_divisibility a d u v w z cop hd hc
  have e : (a+d*u)+(a+d*v)-((a+d*w)+(a+d*z)) = (2*d^2)*k := by
    linear_combination d*hk
  rw [e]
  split_ifs with h
  · exact dvd_mul_right _ _
  · have prime : (3:ℤ) ∣ (2*d^2)*k := by
      rw [← e]
      exact dvd_trans (by decide : (3:ℤ) ∣ 6) (pair_sum_dvd_six hc)
    have cop2 : IsCoprime (3:ℤ) 2 := ⟨1,-1,by decide⟩
    obtain ⟨l,rfl⟩ := (cop2.mul_right (coprime_three h).symm.pow_right).dvd_of_dvd_mul_left prime
    exact ⟨l,by ring⟩

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.index_pair_divisibility
