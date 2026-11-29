import Erdos478HomogeneousStartForm
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Rational lifts of any starting index -/
namespace Erdos478.RationalStarts
open Finset
noncomputable section

/-- Dirichlet's denominator budget for the exact congruence used by the gap form. -/
theorem rectangular_lift (p i m : ℕ) (hp : 0<p) (hm : 0<m) :
    ∃ b : ℕ, 0<b ∧ b≤m ∧ ∃ a : ℤ, (a:ZMod p)=(b:ZMod p)*i ∧ (m+1)*a.natAbs≤p := by
  obtain ⟨b,hb,bm,h⟩ := Real.exists_nat_abs_mul_sub_round_le ((i:ℝ)/p) hm
  let j : ℤ := round ((b:ℝ)*((i:ℝ)/p))
  let a : ℤ := (b:ℤ)*i-j*p
  refine ⟨b,hb,bm,a,?_,?_⟩
  · simp [a]
  · have pos : (0:ℝ)<p := by exact_mod_cast hp
    have eq : (b:ℝ)*((i:ℝ)/p)-j=(a:ℝ)/p := by
      dsimp only [a]
      push_cast
      field_simp
    change |(b:ℝ)*((i:ℝ)/p)-j|≤1/((m:ℝ)+1) at h
    rw [eq,abs_div,abs_of_pos pos] at h
    have bound := (div_le_div_iff₀ pos (show (0:ℝ)<m+1 by positivity)).mp h
    have val : (a.natAbs:ℝ)=|(a:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    have cast : ((m:ℝ)+1)*a.natAbs≤p := by rw [val];linarith only [bound]
    exact_mod_cast cast

theorem square_lift (p i : ℕ) (hp : 0<p) :
    ∃ b : ℕ, 0<b ∧ ∃ a : ℤ, (a:ZMod p)=(b:ZMod p)*i ∧ max a.natAbs b≤p.sqrt := by
  let m := p.sqrt
  have hm : 0<m := Nat.sqrt_pos.mpr hp
  obtain ⟨b,hb,bm,a,eq,size⟩ := rectangular_lift p i m hp hm
  refine ⟨b,hb,a,eq,max_le ?_ bm⟩
  by_contra! bad
  have large := Nat.mul_le_mul_left (m+1) (show m+1≤a.natAbs by omega)
  exact (Nat.lt_succ_sqrt p).not_ge (large.trans size)

#print axioms rectangular_lift
#print axioms square_lift
end
end Erdos478.RationalStarts
