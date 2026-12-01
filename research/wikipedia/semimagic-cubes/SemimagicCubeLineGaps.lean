import SemimagicCubeChord
import FormalConjectures.Wikipedia.MagicSquares

/-! The three diagonal row-column differences sum to zero and none vanishes. -/

set_option pp.fullNames true

namespace MagicSquares.CubeSpacing

theorem three_gaps {D u v w : ℤ} (hd : 0 < D) (hu : D ∣ u) (hv : D ∣ v) (hw : D ∣ w)
    (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0) (h : u+v+w=0) :
    2*D ≤ |u| ∨ 2*D ≤ |v| ∨ 2*D ≤ |w| := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  obtain ⟨c,rfl⟩ := hw
  have sum : a+b+c=0 := (mul_eq_zero.mp (show D*(a+b+c)=0 by linear_combination h)).resolve_left hd.ne'
  have ne₁ : a ≠ 0 := right_ne_zero_of_mul nu
  have ne₂ : b ≠ 0 := right_ne_zero_of_mul nv
  have ne₃ : c ≠ 0 := right_ne_zero_of_mul nw
  simp only [abs_mul,abs_of_pos hd]
  have big : 2 ≤ |a| ∨ 2 ≤ |b| ∨ 2 ≤ |c| := by
    by_contra! small
    rw [abs_lt,abs_lt,abs_lt] at small
    omega
  rcases big with h|h|h
  · exact Or.inl (by simpa only [mul_comm 2 D] using mul_le_mul_of_nonneg_left h hd.le)
  · exact Or.inr (Or.inl (by simpa only [mul_comm 2 D] using mul_le_mul_of_nonneg_left h hd.le))
  · exact Or.inr (Or.inr (by simpa only [mul_comm 2 D] using mul_le_mul_of_nonneg_left h hd.le))

/-- Every cube is congruent to its root modulo six. -/
theorem cube_residue (x : ℤ) : x^3 ≡ x [ZMOD 6] := by
  have hh := Int.mod_modEq x 6
  have red : (x%6)^3 ≡ (x%6) [ZMOD 6] := by
    have lo := Int.emod_nonneg x (by decide : (6:ℤ)≠0)
    have hi := Int.emod_lt_of_pos x (by decide : (0:ℤ)<6)
    interval_cases (x%6) <;> decide
  exact ((hh.pow 3).symm.trans red).trans hh

theorem pair_sum_dvd_six {a b c d : ℤ} (eqn : a^3+b^3=c^3+d^3) : (6:ℤ) ∣ a+b-(c+d) := by
  apply Int.modEq_iff_dvd.mp
  calc
    c+d ≡ c^3+d^3 [ZMOD 6] := ((cube_residue c).add (cube_residue d)).symm
    _ = a^3+b^3 := eqn.symm
    _ ≡ a+b [ZMOD 6] := (cube_residue a).add (cube_residue b)

end MagicSquares.CubeSpacing

#print axioms MagicSquares.CubeSpacing.three_gaps
#print axioms MagicSquares.CubeSpacing.pair_sum_dvd_six
