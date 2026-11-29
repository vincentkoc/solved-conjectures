import Green53CleanLayoutCount

/-! # Exponentially few tuples fail any of the uniform difference tests -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

theorem layout_failure_rate (K n D r s : ℕ) (large : 64≤n) (logsize : 16*(K+1)≤2^s)
    (short : 16*(s*D)≤n) (cap : r≤D) (rn : r≤n) (fixed : K^2+K+1≤2^(n/16)) :
    (univ.filter fun b : Fin K → Frame n => ¬clean_layout b D r).card * 2^(n/8) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  let B : ℕ := 2^(n/4+2)
  have small (J : Type) [Fintype J] [DecidableEq J] (hJ : Fintype.card J≤(K+1)*n) :
      (small_subsets J D).card+1 ≤ B := by
    have h := small_subset_volume (J:=J) K n D s hJ logsize short
    have pos : 2^1 ≤ 2^(n/4+1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [B]
    rw [show n/4+2=n/4+1+1 by omega,pow_succ]
    omega
  have shorter : short_supports K n D ⊆ small_subsets (Fin K × Fin n) D :=
    fun T h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have v := small (Fin K × Fin n) (by simp; nlinarith)
  have w := small (Fin n) (by simp; nlinarith)
  have hv : (short_supports K n D).card+1≤B := (Nat.add_le_add_right (card_le_card shorter) 1).trans v
  have hw : (near_words n r).card≤B := (near_volume cap).trans (by omega)
  have half : B ≤ 2^(n/2) := Nat.pow_le_pow_right (by decide) (show n/4+2≤n/2 by omega)
  have combined :
      (K+1)*2^(n/2)*((short_supports K n D).card+1)+K^2*(near_words n r).card^2 ≤
        (K^2+K+1)*(2^(n/2)*B) := by
    have left := Nat.mul_le_mul_left ((K+1)*2^(n/2)) hv
    have right := Nat.mul_le_mul_left (K^2) (Nat.mul_le_mul (hw.trans half) hw)
    simpa only [sq,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Nat.add_le_add left right
  have saving : (K^2+K+1)*(2^(n/2)*B)*2^(n/8) ≤ 2^n-1 := by
    have z := Nat.mul_le_mul_right (2^(n/8)) (Nat.mul_le_mul_right (2^(n/2)*B) fixed)
    have e : n/16+n/2+(n/4+2)+n/8 < n := by omega
    have pow : 2^(n/16+n/2+(n/4+2)+n/8) < (2:ℕ)^n := Nat.pow_lt_pow_right (by decide) e
    have zz : 2^(n/16)*(2^(n/2)*B)*2^(n/8) < (2:ℕ)^n := by
      simpa only [B,pow_add,Nat.mul_assoc] using pow
    omega
  let all := Fintype.card (Fin K → Frame n)
  have p : 0<2^n-1 := by have h : 2^1≤(2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega); omega
  have h := (layout_count K n D r rn).trans (Nat.mul_le_mul_right _ combined)
  have h₁ := Nat.mul_le_mul_right (2^(n/8)) h
  have h₂ := Nat.mul_le_mul_right all saving
  apply Nat.le_of_mul_le_mul_left (c:=2^n-1) _ p
  calc
    _ ≤ ((K^2+K+1)*(2^(n/2)*B)*2^(n/8))*all := by
      simpa only [all,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h₁
    _ ≤ _ := by simpa only [all,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h₂

end Green53PairedComplements

#print axioms Green53PairedComplements.layout_failure_rate
