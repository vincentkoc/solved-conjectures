import Mathlib

/-! Consecutive integer factors select an odd divisor whose square
forces a negative coefficient in the folded mask. -/
namespace Green33SquareOrder

theorem natural_root {k:ℕ} {a:ℤ} (r:a^2+a=k):∃ t:ℕ,t*(t+1)=k:=by
  by_cases pos:0≤a
  · refine ⟨a.toNat,?_⟩
    have f:(a.toNat:ℤ)*(a.toNat+1)=k:=by rw [Int.toNat_of_nonneg pos];linarith only [r]
    exact_mod_cast f
  let b:ℤ:= -a-1
  have bp:0≤b:=by dsimp only [b];omega
  refine ⟨b.toNat,?_⟩
  have f:(b.toNat:ℤ)*(b.toNat+1)=k:=by rw [Int.toNat_of_nonneg bp];dsimp only [b];nlinarith only [r]
  exact_mod_cast f

theorem odd_divisor (m t:ℕ) (odd:Odd m) (r:t*(t+1)=2*m):
    ∃ d j:ℕ,Odd d ∧ d∣m ∧ t+1=d*j ∧ (j=1 ∨ j=2):=by
  rcases Nat.even_or_odd t with ⟨a,ha⟩|⟨a,ha⟩
  · have mEq:m=(t+1)*a:=by nlinarith only [r,ha,congrArg (fun n:ℕ=>n*(t+1)) ha]
    exact ⟨t+1,1,⟨a,by omega⟩,⟨a,mEq⟩,by simp,Or.inl rfl⟩
  · let d:=a+1
    have eq:t+1=d*2:=by dsimp [d];omega
    have mEq:m=t*d:=by nlinarith only [r,congrArg (fun n:ℕ=>t*n) eq]
    have od:Odd d:=by rw [mEq,Nat.odd_mul] at odd;exact odd.2
    exact ⟨d,2,od,⟨t,by rw [mEq,mul_comm]⟩,eq,Or.inr rfl⟩

theorem negative_contradiction (m t d j:ℕ) (large:2 < m) (r:t*(t+1)=2*m)
    (odd:Odd d) (fact:t+1=d*j) (j12:j=1 ∨ j=2)
    (bd:0≤(d:ℤ)^2*(-((t:ℤ)+1))+(-((t:ℤ)+1))^2):False:=by
  have pos:0<d:=by by_contra! none;rw [show d=0 by omega,zero_mul] at fact;omega
  have bound:(d:ℤ)^2≤t+1:=by
    by_contra! bad
    nlinarith only [bd,mul_pos (show 0<(t:ℤ)+1 by positivity) (sub_pos.mpr bad)]
  have nat:d^2≤t+1:=by exact_mod_cast bound
  have cut:d≤j:=by
    apply Nat.le_of_mul_le_mul_left _ pos
    simpa only [←sq,←fact] using nat
  have one:d=1:=by obtain ⟨a,oa⟩:=odd;omega
  rw [one,one_mul] at fact
  have small:t≤1:=by omega
  interval_cases t <;> omega

#print axioms odd_divisor
#print axioms negative_contradiction
end Green33SquareOrder
