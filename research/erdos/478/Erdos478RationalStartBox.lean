import Erdos478RationalStartNorm

/-! # One integer for all rational starts in a height box -/
namespace Erdos478.RationalStarts
open Finset PrimeSpacing
noncomputable section

abbrev Box (A B K : ℕ) := Bool × Fin (A+1) × Fin B × Fin K

def numerator (s : Bool) (j : ℕ) : ℤ := if s then (j:ℤ) else -(j:ℤ)

def entry {A B K : ℕ} (x : Box A B K) : ℕ :=
  let k := x.2.2.2.val+1
  if 2≤k then norm k (numerator x.1 x.2.1) (x.2.2.1.val+1) else 1

def boxCert (A B K : ℕ) := ∏ x : Box A B K, entry x

theorem box_pos (A B K : ℕ) : 0<boxCert A B K := by
  apply prod_pos
  intro x _
  dsimp only [entry]
  split
  · exact norm_pos (by assumption) _ (Nat.zero_lt_succ _)
  · decide

theorem box_dvd {p i k A B K : ℕ} (hp : p.Prime) (hit : Collision p i k) (hk : 2≤k) (kl : k≤K)
    (a : ℤ) (al : a.natAbs≤A) {b : ℕ} (hb : 0<b) (bl : b≤B)
    (lift : (a:ZMod p)=(b:ZMod p)*i) : p∣boxCert A B K := by
  obtain ⟨s,sign⟩ : ∃ s : Bool, numerator s a.natAbs=a := by
    rcases Int.natAbs_eq a with h|h
    · exact ⟨true,by simpa [numerator] using h.symm⟩
    · exact ⟨false,by simpa [numerator] using h.symm⟩
  let x : Box A B K := (s,⟨a.natAbs,by omega⟩,⟨b-1,by omega⟩,⟨k-1,by omega⟩)
  have eq : entry x=norm k a b := by
    simp only [entry,x,Nat.sub_add_cancel (by omega : 1≤k),Nat.sub_add_cancel hb,if_pos hk,sign]
  exact (prime_dvd_norm hp hit a b lift).trans (eq ▸ dvd_prod_of_mem entry (mem_univ x))

theorem box_bound (A B K : ℕ) :
    boxCert A B K≤(2*(A+B*K+1))^(2*(A+1)*B*K^2) := by
  let base := 2*(A+B*K+1)
  have pos : 0<base := by dsimp [base];omega
  have bound (x : Box A B K) : entry x≤base^K := by
    let k := x.2.2.2.val+1
    let b := x.2.2.1.val+1
    let a := numerator x.1 x.2.1
    have kl : k≤K := x.2.2.2.isLt
    have bl : b≤B := x.2.2.1.isLt
    have al : a.natAbs≤A := by
      have := x.2.1.isLt
      cases h : x.1 <;> simp [a,numerator,h] <;> omega
    change (if 2≤k then norm k a b else 1)≤_
    split
    · rename_i hk
      have le : a.natAbs+b*k≤A+B*K+1 := by have := Nat.mul_le_mul bl kl;omega
      have one : 2≤2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k))
      calc
        _≤2*(a.natAbs+b*k)^k := norm_le k a b (by omega)
        _≤2^k*(A+B*K+1)^k := Nat.mul_le_mul one (Nat.pow_le_pow_left le _)
        _=base^k := (Nat.mul_pow ..).symm
        _≤base^K := Nat.pow_le_pow_right pos kl
    · exact Nat.one_le_pow _ _ pos
  calc
    _ ≤ ∏ _x : Box A B K, base^K := prod_le_prod' fun x _ => bound x
    _ = _ := by
      simp only [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,←pow_mul,Box]
      congr 1
      ring

#print axioms Box
#print axioms numerator
#print axioms entry
#print axioms boxCert
#print axioms box_pos
#print axioms box_dvd
#print axioms box_bound
end
end Erdos478.RationalStarts
