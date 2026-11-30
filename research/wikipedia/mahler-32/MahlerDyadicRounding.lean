import FormalConjectures.Wikipedia.Mahler32

/-! # Rounding and dyadic shifts in Mahler's integer dynamics -/

namespace Mahler32.Survivors

def step (m : ℕ) : ℕ := (3*m+1)/2

def orbit : ℕ → ℕ → ℕ
  | 0,m => m
  | k+1,m => step (orbit k m)

theorem twice_step (m : ℕ) : 2*step m = 3*m + m%2 := by unfold step; omega

theorem step_shift (m t : ℕ) : step (m+2*t) = step m+3*t := by unfold step; omega

theorem orbit_shift (k m t : ℕ) : orbit k (m+2^k*t) = orbit k m+3^k*t := by
  induction k generalizing m t with
  | zero => simp [orbit]
  | succ k ih =>
    simp only [orbit,pow_succ]
    rw [show 2^k*2*t=2^k*(2*t) by ring,ih,show 3^k*(2*t)=2*(3^k*t) by ring,step_shift]
    ring

theorem orbit_parity_flip (k m : ℕ) : orbit k (m+2^k)%2 = 1-orbit k m%2 := by
  have shift := orbit_shift k m 1
  simp only [Nat.mul_one] at shift
  have odd : 3^k%2=1 := by simp [Nat.pow_mod]
  omega

theorem real_step (m : ℕ) : (step m:ℝ) = (3/2)*(m:ℝ)+(m%2:ℕ)/2 := by
  have e : (2:ℝ)*(step m:ℝ) = 3*(m:ℝ)+(m%2:ℕ) := by exact_mod_cast twice_step m
  linarith

theorem half_step {m : ℕ} {u : ℝ} (hu : 0≤u) (hu' : u<1)
    (h : Int.fract (((m:ℝ)+u/2)*(3/2)) < 1/2) :
    (step m:ℝ) ≤ ((m:ℝ)+u/2)*(3/2) ∧ ((m:ℝ)+u/2)*(3/2)<step m+1/2 := by
  let y := ((m:ℝ)+u/2)*(3/2)
  have s := real_step m
  have r : (m%2:ℕ) ≤ (1:ℝ) := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt m (by decide : 0<2))
  have r0 : (0:ℝ) ≤ (m%2:ℕ) := by positivity
  have f : y-(⌊y⌋:ℤ) < 1/2 := h
  have low : (step m:ℤ)-1 < ⌊y⌋ := by
    have : (step m:ℝ)-1 < (⌊y⌋:ℝ) := by dsimp only [y] at f; linarith
    exact_mod_cast this
  have high : ⌊y⌋ < (step m:ℤ)+1 := by
    have l := Int.floor_le y
    have : (⌊y⌋:ℝ)<(step m:ℝ)+1 := by dsimp only [y] at l; linarith
    exact_mod_cast this
  have same : ⌊y⌋ = (step m:ℤ) := by omega
  have l := Int.floor_le y
  rw [same,Int.cast_natCast] at l f
  exact ⟨l,by change y < _; linarith⟩

end Mahler32.Survivors

#print axioms Mahler32.Survivors.twice_step
#print axioms Mahler32.Survivors.step_shift
#print axioms Mahler32.Survivors.orbit_shift
#print axioms Mahler32.Survivors.orbit_parity_flip
#print axioms Mahler32.Survivors.real_step
#print axioms Mahler32.Survivors.half_step
