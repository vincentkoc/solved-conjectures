import MahlerDyadicRounding

/-! # Lengths of the two branches of a finite Mahler cylinder -/

namespace Mahler32.Survivors

noncomputable def child (b : ℕ) (l : ℝ) : ℝ :=
  if b=0 then min 1 ((3/2)*l) else max 0 ((3/2)*l-1)

noncomputable def cap : ℕ → ℕ → ℝ
  | 0,_ => 1
  | k+1,m => child (orbit k m%2) (cap k m)

theorem child_bounds {l : ℝ} (hl : 0≤l) (hl' : l≤1) (b : ℕ) :
    0≤child b l ∧ child b l≤1 := by
  unfold child
  split_ifs
  · exact ⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩

theorem cap_bounds (k m : ℕ) : 0≤cap k m ∧ cap k m≤1 := by
  induction k with
  | zero => norm_num [cap]
  | succ k h => exact child_bounds h.1 h.2 _

theorem cap_shift (k m t : ℕ) : cap k (m+2^k*t) = cap k m := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [cap,pow_succ]
    rw [show 2^k*2*t=2^k*(2*t) by ring,ih,orbit_shift,
      show 3^k*(2*t)=2*(3^k*t) by ring]
    congr 1
    omega

theorem children (k m : ℕ) :
    cap (k+1) m + cap (k+1) (m+2^k) = (3/2)*cap k m := by
  have same := cap_shift k m 1
  simp only [Nat.mul_one] at same
  simp only [cap,orbit_parity_flip,same]
  have d : orbit k m%2=0 ∨ orbit k m%2=1 := by omega
  rcases d with d|d <;> rw [d] <;> norm_num [child] <;>
    cases le_total ((3/2)*cap k m) 1 with
    | inl h => rw [min_eq_right h,max_eq_left (by linarith)] <;> ring
    | inr h => rw [min_eq_left h,max_eq_right (by linarith)] <;> ring

/-- A surviving child reaches normalized endpoint `u` precisely on this half-open interval. -/
theorem child_reachable {b : ℕ} (hb : b≤1) {l u : ℝ} (hl : 0≤l) (hl' : l≤1) :
    (0≤u ∧ u<child b l) ↔
      (0≤u ∧ u<1 ∧ ∃ v : ℝ, 0≤v ∧ v<l ∧ u=(3/2)*v-(b:ℝ)) := by
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · simp only [child,if_true,Nat.cast_zero,sub_zero,lt_min_iff]
    constructor
    · rintro ⟨h,h₁,h₂⟩
      exact ⟨h,h₁,2*u/3,by linarith,by linarith,by ring⟩
    · rintro ⟨h,h₁,v,_,hv,rfl⟩
      exact ⟨h,h₁,by linarith⟩
  · simp only [child,one_ne_zero,if_false,Nat.cast_one,lt_max_iff]
    constructor
    · rintro ⟨h,hn|h₂⟩
      · linarith
      · exact ⟨h,by linarith,2*(u+1)/3,by linarith,by linarith,by ring⟩
    · rintro ⟨h,_,v,_,hv,rfl⟩
      exact ⟨h,Or.inr (by linarith)⟩

end Mahler32.Survivors

#print axioms Mahler32.Survivors.child_bounds
#print axioms Mahler32.Survivors.cap_bounds
#print axioms Mahler32.Survivors.cap_shift
#print axioms Mahler32.Survivors.children
#print axioms Mahler32.Survivors.child_reachable
