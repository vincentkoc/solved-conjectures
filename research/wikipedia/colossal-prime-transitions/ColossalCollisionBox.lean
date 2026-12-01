import ColossalThresholdCollisions
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log

/-! Every collision comes from an explicitly bounded box of prime-power coordinates. -/

set_option pp.fullNames true

open Real Finset

namespace ColossallyAbundantNumber.PrimeTransitions

def levelBound (X : ℕ) : ℕ := 2*Nat.log 2 (2*(X+1))+1

noncomputable def cubicBound (X : ℕ) : ℕ :=
  ⌊((levelBound X:ℝ)*((X:ℝ)+1))^((3:ℝ)⁻¹)⌋₊

private theorem level_le {d X : ℕ} (h : 2^d ≤ d*(X+1)) : d ≤ levelBound X := by
  let k := d/2
  have low : k+k ≤ d := by dsimp [k]; omega
  have high : d ≤ 2*k+1 := by dsimp [k]; omega
  have ds : d ≤ 2*(2^k) := by have := k.lt_two_pow_self; omega
  have cmp : (2^k)*(2^k) ≤ (2^k)*(2*(X+1)) := by
    calc
      _ = (2:ℕ)^(k+k) := (pow_add _ _ _).symm
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) low
      _ ≤ d*(X+1) := h
      _ ≤ _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (X+1) ds
  have bound : 2^k ≤ 2*(X+1) := Nat.le_of_mul_le_mul_left cmp (by positivity)
  have lk := Nat.le_log_of_pow_le (by decide : 1<2) bound
  unfold levelBound
  omega

theorem collision_box {p q j X : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p≤X) (ne : q≠p)
    (h : (q:ℝ)^first p=marginal q j) :
    (j=1 ∧ q≤Nat.sqrt (2*(X+1))) ∨
      (2≤j ∧ j<levelBound X ∧ q≤cubicBound X) := by
  have pos := tie_index_pos hp.one_lt hq.one_lt ne h
  have pow := (tie_power_bound hp.one_lt hq h).trans (Nat.mul_le_mul_left (j+1) (Nat.succ_le_succ lt))
  by_cases e : j=1
  · subst j
    exact Or.inl ⟨rfl,Nat.le_sqrt'.mpr pow⟩
  have lim := level_le ((Nat.pow_le_pow_left hq.two_le _).trans pow)
  have jd : 3≤j+1 := by omega
  have cube : q^3 ≤ levelBound X*(X+1) :=
    (Nat.pow_le_pow_right hq.pos jd).trans (pow.trans (Nat.mul_le_mul_right (X+1) lim))
  refine Or.inr ⟨by omega,by omega,Nat.le_floor ?_⟩
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : 0<(3:ℝ))).mpr
  rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast cube

end ColossallyAbundantNumber.PrimeTransitions

#print axioms ColossallyAbundantNumber.PrimeTransitions.collision_box
