import RudinRootCountRanges
import RudinPolynomialExtremal

/-! Comparing the two local residue bounds to the canonical progression 24j+1. -/

set_option pp.fullNames true

open RudinsConjecture.ResidueBounds

namespace RudinsConjecture.Agreement

def eighthRoot (N : ℕ) := N.sqrt.sqrt.sqrt

theorem eighth_scale (N : ℕ) :
    (eighthRoot N)^8 ≤ N ∧ N < (eighthRoot N+1)^8 := by
  let s := N.sqrt
  let v := s.sqrt
  let t := v.sqrt
  have a : s^2 ≤ N := Nat.sqrt_le' _
  have b : v^2 ≤ s := Nat.sqrt_le' _
  have c : t^2 ≤ v := Nat.sqrt_le' _
  have a' : N < (s+1)^2 := Nat.lt_succ_sqrt' _
  have b' : s+1 ≤ (v+1)^2 := Nat.lt_succ_sqrt' _
  have c' : v+1 ≤ (t+1)^2 := Nat.lt_succ_sqrt' _
  have low := (Nat.pow_le_pow_left ((Nat.pow_le_pow_left c 2).trans b) 2).trans a
  have high := a'.trans_le (Nat.pow_le_pow_left (b'.trans (Nat.pow_le_pow_left c' 2)) 2)
  change t^8 ≤ N ∧ N < (t+1)^8
  exact ⟨by simpa only [←pow_mul] using low,by simpa only [←pow_mul] using high⟩

theorem canonical_lower {N : ℕ} (hs : 16 ≤ N.sqrt) : N.sqrt < Q N 24 1 := by
  let s := N.sqrt
  let k := s/3
  have h : 3*k ≤ s := by simpa only [k,Nat.mul_comm 3] using Nat.div_mul_le_self s 3
  have hh : 6*k^2 ≤ s^2 := by nlinarith only [Nat.pow_le_pow_left h 2, Nat.zero_le (k^2)]
  apply lt_of_lt_of_le _ (canonical_four N k (hh.trans (Nat.sqrt_le' N)))
  change s < 4*(s/3)
  dsimp only [s] at *
  omega

theorem short_fiber_bound {N C R : ℕ} (small : R^4 ≤ C*N)
    (hu : 32*(C+1)+8 ≤ eighthRoot N) :
    R*(2*(eighthRoot N+3)) < N.sqrt := by
  let t := eighthRoot N
  have tsize : 32*(C+1)+8 ≤ t := hu
  obtain ⟨lo,hi⟩ := eighth_scale N
  change t^8 ≤ N at lo
  change N < (t+1)^8 at hi
  have bound : R ≤ (C+1)*(t+1)^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
    have cc : C ≤ (C+1)^4 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    calc
      _ ≤ C*N := small
      _ ≤ (C+1)^4*(t+1)^8 := Nat.mul_le_mul cc hi.le
      _ = _ := by ring
  have t₁ : t+1 ≤ 2*t := by omega
  have t₂ : 2*(t+3) ≤ 4*t := by omega
  have prod := Nat.mul_le_mul (bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t₁ 2))) t₂
  have final : t^4 ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa [←pow_add] using lo)
  apply lt_of_lt_of_le _ final
  apply lt_of_le_of_lt prod
  calc
    _ = 16*(C+1)*t^3 := by ring
    _ < t*t^3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = t^4 := by ring

end RudinsConjecture.Agreement

#print axioms RudinsConjecture.Agreement.eighth_scale
#print axioms RudinsConjecture.Agreement.short_fiber_bound
