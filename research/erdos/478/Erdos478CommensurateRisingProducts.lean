import Erdos478RisingBalanceUniqueness

/-! # Equal reduced powers fix the lattice of possible matching index pairs -/
namespace Erdos478.RisingOverlaps

theorem proportional_powers {q r h k H K : ℕ} (hq : 1<q) (e : q^h=r^k) (E : q^H=r^K) :
    h*K=H*k := by
  apply (Nat.pow_right_injective hq)
  calc
    q^(h*K)=(q^h)^K := pow_mul ..
    _ = (r^k)^K := by rw [e]
    _ = (r^K)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm k K]
    _ = (q^H)^k := by rw [E]
    _ = q^(H*k) := (pow_mul ..).symm

theorem common_strides {h k H K : ℕ} (hh : 0<h) (hk : 0<k) (eq : h*K=H*k) :
    ∃ a b m n : ℕ,0<a ∧ 0<b ∧ 0<m ∧ h=m*a ∧ k=m*b ∧ H=n*a ∧ K=n*b := by
  let m := h.gcd k
  let a := h/m
  let b := k/m
  have mp : 0<m := Nat.gcd_pos_of_pos_left _ hh
  have ha : m*a=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)
  have kb : m*b=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right h k)
  have ap : 0<a := Nat.pos_of_mul_pos_left (ha ▸ hh)
  have bp : 0<b := Nat.pos_of_mul_pos_left (kb ▸ hk)
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd mp
  have e : a*K=b*H := by
    apply Nat.eq_of_mul_eq_mul_left mp
    rw [←mul_assoc,ha,←mul_assoc,kb,mul_comm k H,eq]
  have dv : a∣H := cop.dvd_of_dvd_mul_left (e ▸ dvd_mul_right a K)
  obtain ⟨n,rfl⟩ := dv
  have f : K=n*b := by
    apply Nat.eq_of_mul_eq_mul_left ap
    rw [e]
    ac_rfl
  exact ⟨a,b,m,n,ap,bp,mp,ha.symm,kb.symm,mul_comm ..,f⟩

theorem no_second_forward_balance {x y : ℚ} (hx : 0<x) (hy : 0<y)
    {q r h k H K : ℕ} (hq : 1<q) (hh : 0<h) (hk : 0<k) (later : h<H) (different : h≠k)
    (first : q^h=r^k) (last : q^H=r^K) (same : rise x h=rise y k) :
    rise x H≠rise y K := by
  obtain ⟨a,b,m,n,_,bp,mp,rfl,rfl,rfl,rfl⟩ := common_strides hh hk (proportional_powers hq first last)
  have mn : m<n := Nat.lt_of_mul_lt_mul_right later
  rcases lt_trichotomy a b with ab|ab|ba
  · have zero : 0<a := Nat.pos_of_mul_pos_left hh
    exact (after_balance hy hx zero ab mp mn same.symm).ne
  · exact (different (ab ▸ rfl)).elim
  · exact (after_balance hx hy bp ba mp mn same).ne'

#print axioms proportional_powers
#print axioms common_strides
#print axioms no_second_forward_balance
end Erdos478.RisingOverlaps
