import Mathlib

/-! Backward uniqueness for a binary recurrence with a two-root tail. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section
variable {K : Type*} [Field K]

/-- Two distinct, active, nonzero roots on the tail force the same formula at
the initial indices, even when invertibility of the given recurrence is unknown. -/
theorem continue_two_root_tail {f : ℕ → K} {a b A B t s : K}
    (ab : a≠b) (a0 : a≠0) (b0 : b≠0) (A0 : A≠0) (B0 : B≠0)
    (recurrence : ∀ n, f (n+2)=t*f (n+1)+s*f n)
    (tail : ∀ n : ℕ, f (n+2)=A*a^(n+2)+B*b^(n+2)) :
    ∀ n : ℕ, f n=A*a^n+B*b^n := by
  let x := A*a^2*(a^2-t*a-s)
  let y := B*b^2*(b^2-t*b-s)
  have residual (n : ℕ) : x*a^n+y*b^n=0 := by
    have h := recurrence (n+2)
    rw [tail (n+2),tail (n+1),tail n] at h
    simp only [pow_add,pow_one] at h
    dsimp [x,y]
    linear_combination h
  have h0 := residual 0
  have h1 := residual 1
  simp only [pow_zero,mul_one] at h0
  simp only [pow_one] at h1
  have xa : x=0 := (mul_eq_zero.mp (show x*(a-b)=0 by linear_combination h1-b*h0)).resolve_right
    (sub_ne_zero.mpr ab)
  have yb : y=0 := by simpa only [xa,zero_add] using h0
  have pa : a^2-t*a-s=0 := (mul_eq_zero.mp xa).resolve_left (mul_ne_zero A0 (pow_ne_zero _ a0))
  have pb : b^2-t*b-s=0 := (mul_eq_zero.mp yb).resolve_left (mul_ne_zero B0 (pow_ne_zero _ b0))
  have tr : a+b-t=0 := (mul_eq_zero.mp (show (a-b)*(a+b-t)=0 by linear_combination pa-pb)).resolve_left
    (sub_ne_zero.mpr ab)
  have det : s= -(a*b) := by linear_combination -pa+a*tr
  have sn : s≠0 := det.trans_ne (neg_ne_zero.mpr (mul_ne_zero a0 b0))
  let g (n : ℕ) := A*a^n+B*b^n
  have canonical (n : ℕ) : g (n+2)=t*g (n+1)+s*g n := by
    dsimp [g]; simp only [pow_add,pow_one]
    linear_combination A*a^n*pa+B*b^n*pb
  have back (n : ℕ) (one : f (n+1)=g (n+1)) (two : f (n+2)=g (n+2)) : f n=g n := by
    have h := recurrence n
    rw [two,one,canonical] at h
    exact (mul_left_cancel₀ sn (add_left_cancel h)).symm
  have first := back 1 (tail 0) (tail 1)
  intro n
  match n with
  | 0 => exact back 0 first (tail 0)
  | 1 => exact first
  | n+2 => exact tail n

#print axioms continue_two_root_tail
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
