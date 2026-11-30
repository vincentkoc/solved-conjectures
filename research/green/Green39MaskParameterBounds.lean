import Mathlib

/-! # Width and crowding parameters for a linear translate budget -/

open Real Finset
open scoped Topology

namespace Green39MaskParameterBounds

noncomputable def a (B : ℕ) : ℝ := 1/(32*((B:ℝ)+1))
noncomputable def width (B k : ℕ) : ℕ := ⌈(1+a B/8)*(k:ℝ)*log k⌉₊
noncomputable def crowd (B k : ℕ) : ℕ := ⌊a B*log k⌋₊

theorem positive (B : ℕ) : 0 < a B := by dsimp [a];positivity

theorem small (B : ℕ) : a B ≤ 1/32 ∧ a B*(B:ℝ) ≤ 1/32 := by
  have h : 0 < 32*((B:ℝ)+1) := by positivity
  dsimp [a]
  constructor
  · apply (div_le_iff₀ h).mpr
    linarith only [Nat.cast_nonneg (α:=ℝ) B]
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ h).mpr
    linarith

theorem rounding (B k : ℕ) (hh : 8 ≤ a B*log k) (hk : 1 ≤ k) :
    ((1+a B/8)*(k:ℝ)*log k ≤ width B k ∧ (width B k:ℝ) ≤ (1+a B/8)*(k:ℝ)*log k+1) ∧
    (0 < crowd B k ∧ (3*a B/4)*log k ≤ crowd B k ∧ (crowd B k:ℝ) ≤ a B*log k) := by
  have hl := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have ap := positive B
  have nn : 0 ≤ (1+a B/8)*(k:ℝ)*log k := by positivity
  have nf : 0 ≤ a B*log k := by linarith
  have hi := Nat.lt_floor_add_one (a B*log k)
  have lo := Nat.floor_le nf
  change a B*log k < (crowd B k:ℝ)+1 at hi
  have pp : 0 < crowd B k := by
    by_contra hn
    have z : crowd B k=0 := by omega
    rw [z,Nat.cast_zero] at hi
    linarith
  exact ⟨⟨Nat.le_ceil _,(Nat.ceil_lt_add_one nn).le⟩,pp,
    (by linarith only [hi,hh]),lo⟩

theorem cast_loss (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
  rcases le_total y x with le|le
  · rw [Nat.cast_sub le]
  · rw [Nat.sub_eq_zero_of_le le,Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast le)

theorem free_size {m k r B : ℕ} {h : ℝ} (hk : 1 ≤ k) (hh : 0 ≤ h)
    (wide : (k:ℝ)*h ≤ m) (few : (r:ℝ) ≤ a B*h) :
    (k:ℝ)*h/2 ≤ ((m+k-1-2*r*B*(2*k)+1-r:ℕ):ℝ) := by
  have room := cast_loss (m+k) 1
  have first := cast_loss (m+k-1) (2*r*B*(2*k))
  have last := cast_loss (m+k-1-2*r*B*(2*k)+1) r
  push_cast at room first last
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have smallB := (small B).2
  have sa := (small B).1
  have rB := mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (α:=ℝ) B)
  have Bh := mul_le_mul_of_nonneg_right smallB hh
  have rBh : (r:ℝ)*B ≤ h/32 := by linarith only [rB,Bh]
  have kB := mul_le_mul_of_nonneg_right rBh (Nat.cast_nonneg (α:=ℝ) k)
  have ar := mul_le_mul_of_nonneg_right sa hh
  have hh' := mul_le_mul_of_nonneg_right kp hh
  linarith only [room,first,last,kp,wide,kB,hh',ar,few]

theorem abundance {m k r B : ℕ} {h s : ℝ} (hk : 1 ≤ k) (hh : 0 ≤ h) (sp : 0 ≤ s)
    (sample : 1 ≤ 2*(k:ℝ)*s) (wide : (k:ℝ)*h ≤ m) (few : (r:ℝ) ≤ a B*h) :
    exp 1*(r:ℝ) ≤ ((m+k-1-2*r*B*(2*k)+1-r:ℕ):ℝ)*s := by
  have x := mul_le_mul_of_nonneg_right (free_size hk hh wide few) sp
  have y := mul_le_mul_of_nonneg_right sample hh
  have z := mul_le_mul_of_nonneg_right exp_one_lt_three.le (Nat.cast_nonneg (α:=ℝ) r)
  have q := mul_le_mul_of_nonneg_right (small B).1 hh
  linarith only [x,y,z,few,q,hh]

#print axioms small
#print axioms rounding
#print axioms free_size
#print axioms abundance

end Green39MaskParameterBounds
