import Mathlib

/-! Short primitive integer vectors in the congruence lattice of a quadratic residue. -/
namespace HosoyaQuadraticWitness

structure Vector (p r : ℕ) (x y : ℤ) : Prop where
  primitive : IsCoprime x y
  positive : 0<y
  below : y<p
  congruence : x ≡ (r:ℤ)*y [ZMOD (p:ℤ)]
  shortX : |x|≤(p.sqrt:ℤ)+1
  shortY : |y|≤(p.sqrt:ℤ)+1

theorem short_vector {p : ℕ} (prime : p.Prime) (r : ℕ) : ∃ x y, Vector p r x y := by
  let n := p.sqrt
  have np : 0<n := Nat.sqrt_pos.mpr prime.pos
  have below : n<p := Nat.sqrt_lt_self prime.one_lt
  obtain ⟨q,approximation,den⟩ := Real.exists_rat_abs_sub_le_and_den_le ((r:ℝ)/p) np
  let y : ℤ := q.den
  let x : ℤ := r*y-p*q.num
  have yp : 0<y := by dsimp [y];exact_mod_cast q.den_pos
  have ylt : y<p := by dsimp [y];exact_mod_cast den.trans_lt below
  have prim₁ : IsCoprime (p:ℤ) y := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_natCast,y] using
      (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt q.den_pos (den.trans_lt below))))
  have prim₂ : IsCoprime q.num y := Int.isCoprime_iff_nat_coprime.mpr (by simpa [y] using q.reduced)
  refine ⟨x,y,⟨by simpa [x] using prim₁.mul_left prim₂,yp,ylt,?_,?_,?_⟩⟩
  · simp [x,Int.modEq_iff_dvd]
  · have ppos : (0:ℝ)<p := by exact_mod_cast prime.pos
    have ypos : (0:ℝ)<q.den := by exact_mod_cast q.den_pos
    have denom : (0:ℝ)<((n:ℝ)+1)*q.den := by positivity
    have qeq : (q:ℝ)=q.num/(q.den:ℝ) := Rat.cast_def q
    have xeq : (x:ℝ)=((r:ℝ)/p-q)*(p*q.den) := by
      dsimp [x,y];push_cast;rw [qeq];field_simp
    have rhs : (1/(((n:ℝ)+1)*q.den))*(p*q.den)=p/((n:ℝ)+1) := by field_simp
    have bound : |(x:ℝ)|≤p/((n:ℝ)+1) := by
      rw [xeq,abs_mul,abs_of_pos (mul_pos ppos ypos),←rhs]
      exact mul_le_mul_of_nonneg_right approximation (by positivity)
    have ceiling : (p:ℝ)<((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast Nat.lt_succ_sqrt p
    have small := bound.trans_lt ((div_lt_iff₀ (by positivity)).mpr ceiling)
    exact_mod_cast small.le
  · rw [abs_of_pos yp];dsimp [y];exact_mod_cast den.trans (Nat.le_succ n)

#print axioms short_vector
end HosoyaQuadraticWitness
