import Green53SmallLayoutFamily
import Green53CollectingShiftTrials

/-! # One exponentially small exceptional set for all localized shift tests -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs
open scoped Classical

private theorem rank_exponent (n b u : ℕ) (num : 256≤n) (hb : 64*b≤n) (hu : 128*u≤n) :
    n/64+(n/4+2)+(n/2+b+u)+(n/8+3) ≤ n-n/32-2 := by
  have h : n/64+(n/4+2)+(n/2+b+u)+(n/8+3)+n/32+2≤n := by
    linarith only [Nat.div_mul_le_self n 64,Nat.div_mul_le_self n 4,Nat.div_mul_le_self n 2,
      Nat.div_mul_le_self n 8,Nat.div_mul_le_self n 32,num,hb,hu]
  exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le (by omega))

private theorem cap_exponent (n : ℕ) (num : 256≤n) :
    n/32+(n/4+2)*2≤n-n/32-2 := by
  have h : (n/32+(n/4+2)*2)+2+n/32≤n := by
    linarith only [Nat.div_mul_le_self n 32,Nat.div_mul_le_self n 4,num]
  exact Nat.le_sub_of_add_le (Nat.le_sub_of_add_le h)

theorem growing_failure_rate {K n M t u : ℕ} [NeZero M] (num : 256≤n)
    (choices : 128*((K+1)*M)≤n) (bins : 64*(K*(n/M+1))≤n)
    (rare : 128*u≤n) (short : 1024*((K+1)*t)≤n) :
    ((bin_failures K n M t u) ∪ collision_frames K (near_words n u)).card * 2^(n/32) ≤
      Fintype.card (Fin K → Frame n) := by
  have ranks := bin_choices K M n (NeZero.pos M) choices
  have masks := exceptional_masks n u rare
  have samples := sampled_masks K n t short
  let h := n-n/32-2
  have left : (K+1)*M^K*(small_subsets (Fin n) u).card*2^(n/2+K*(n/M+1)+u)*
      ((short_supports K n t).card+1) ≤ 2^h := by
    have m := Nat.mul_le_mul (Nat.mul_le_mul_right (2^(n/2+K*(n/M+1)+u)) (Nat.mul_le_mul ranks.1 masks)) samples
    rw [←pow_add,←pow_add,←pow_add] at m
    exact m.trans (Nat.pow_le_pow_right (by decide) (rank_exponent n _ u num bins rare))
  have right : K^2*(near_words n u).card^2≤2^h := by
    have m := Nat.mul_le_mul ranks.2 (Nat.pow_le_pow_left ((near_volume (le_refl u)).trans masks) 2)
    rw [←pow_mul,←pow_add] at m
    exact m.trans (Nat.pow_le_pow_right (by decide) (cap_exponent n num))
  have tot := joint_bin_trials K n M t u (by clear ranks samples masks left right; omega)
  let all := Fintype.card (Fin K → Frame n)
  have combined := Nat.mul_le_mul_right (2^(n/32)) (tot.trans (Nat.mul_le_mul_right _ (Nat.add_le_add left right)))
  have small : (2^h+2^h)*2^(n/32) ≤ 2^n-1 := by
    have pow : (2:ℕ)^(h+1+n/32)<2^n := Nat.pow_lt_pow_right (by decide) (by clear combined tot right left samples masks ranks bins choices rare short; dsimp [h]; omega)
    rw [show (2:ℕ)^h+2^h = 2^(h+1) by rw [pow_succ]; omega,←pow_add]
    exact Nat.le_sub_one_of_lt pow
  have p : 0<2^n-1 := by have h : 2^1≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega); omega
  apply Nat.le_of_mul_le_mul_left (c:=2^n-1) _ p
  calc
    _ ≤ (2^h+2^h)*2^(n/32)*all := by simpa only [all,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using combined
    _ ≤ _ := by simpa only [all,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right all small

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.growing_failure_rate
