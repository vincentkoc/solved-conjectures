import MahlerCylinderLengths

/-! # Exact finite cylinders for the fractional parts of powers of three halves -/

namespace Mahler32.Survivors

def path (k m : ℕ) (y : ℝ) : Prop :=
  ∀ j≤k, (orbit j m:ℝ) ≤ y*(3/2)^j ∧ y*(3/2)^j < (orbit j m:ℝ)+1/2

def reaches (k m : ℕ) (u : ℝ) : Prop :=
  ∃ y : ℝ, path k m y ∧ y*(3/2)^k = (orbit k m:ℝ)+u/2

theorem reaches_succ {k m : ℕ} {u : ℝ} : reaches (k+1) m u ↔
    0≤u ∧ u<1 ∧ ∃ v : ℝ, reaches k m v ∧ u=(3/2)*v-(orbit k m%2:ℕ) := by
  have step_eq := real_step (orbit k m)
  change (orbit (k+1) m:ℝ) = _ at step_eq
  constructor
  · rintro ⟨y,hy,endpt⟩
    let v := 2*(y*(3/2)^k-(orbit k m:ℝ))
    obtain ⟨l,h⟩ := hy (k+1) le_rfl
    refine ⟨by linarith only [l,endpt],by linarith only [h,endpt],v,
      ⟨y,fun j hj => hy j (Nat.le_succ_of_le hj),by dsimp [v]; ring⟩,?_⟩
    rw [pow_succ] at endpt
    dsimp [v]
    linarith only [endpt,step_eq]
  · rintro ⟨l,h,v,⟨y,hy,hv⟩,eq⟩
    have endpt : y*(3/2)^(k+1)=(orbit (k+1) m:ℝ)+u/2 := by
      rw [pow_succ,← mul_assoc,hv,eq,step_eq]
      ring
    refine ⟨y,?_,endpt⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with hj|rfl
    · exact hy j (by omega)
    · exact ⟨by linarith only [endpt,l],by linarith only [endpt,h]⟩

theorem reaches_iff (k m : ℕ) (u : ℝ) :
    reaches k m u ↔ 0≤u ∧ u<cap k m := by
  induction k generalizing u with
  | zero =>
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨l,r⟩ := hy 0 le_rfl
      simp only [orbit,pow_zero,mul_one] at h l r
      change 0≤u ∧ u<1
      constructor <;> linarith
    · rintro ⟨h,l⟩
      change u<1 at l
      refine ⟨m+u/2,?_,by simp [orbit]⟩
      intro j hj
      obtain rfl : j=0 := by omega
      simp only [orbit,pow_zero,mul_one]
      constructor <;> linarith
  | succ k ih =>
    rw [reaches_succ]
    obtain ⟨hl,hl'⟩ := cap_bounds k m
    simp only [ih,cap]
    simpa only [and_assoc] using (child_reachable (b:=orbit k m%2) (u:=u) (by omega) hl hl').symm

theorem path_iff_fractional {m k : ℕ} {y : ℝ} : path k m y ↔
    (m:ℝ) ≤ y ∧ y < (m:ℝ)+1 ∧
      ∀ j≤k, Int.fract (y*(3/2)^j)<1/2 := by
  constructor
  · intro h
    obtain ⟨h₀,h₁⟩ := h 0 (Nat.zero_le _)
    simp only [orbit,pow_zero,mul_one] at h₀ h₁
    refine ⟨h₀,by linarith,?_⟩
    intro j hj
    obtain ⟨l,r⟩ := h j hj
    have fl : ⌊y*(3/2)^j⌋ = (orbit j m:ℤ) := Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨l,by linarith⟩)
    rw [Int.fract,fl,Int.cast_natCast]; linarith
  · rintro ⟨l,r,f⟩ j hj
    induction j with
    | zero =>
      have fl : ⌊y⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨l,r⟩)
      have h := f 0 (by omega)
      simp only [Int.fract,pow_zero,mul_one,fl,Int.cast_natCast] at h
      simp only [orbit,pow_zero,mul_one]; exact ⟨l,by linarith⟩
    | succ j ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      let v := 2*(y*(3/2)^j-(orbit j m:ℝ))
      have repr : y*(3/2)^j=(orbit j m:ℝ)+v/2 := by dsimp [v]; ring
      have h := f (j+1) hj
      rw [pow_succ,← mul_assoc,repr] at h ⊢
      exact half_step (by dsimp [v]; linarith) (by dsimp [v]; linarith) h

end Mahler32.Survivors

#print axioms Mahler32.Survivors.reaches_succ
#print axioms Mahler32.Survivors.reaches_iff
#print axioms Mahler32.Survivors.path_iff_fractional
