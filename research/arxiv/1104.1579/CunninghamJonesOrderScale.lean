import CunninghamJonesLogarithmicBudget

/-! A single dyadic scale controls the number of large factors, their gcd losses, and small parts. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter
open scoped Topology

def degreeOrderScale (n : ℕ) := 2^(Nat.log 2 n / 8)

theorem order_scale_pos (n : ℕ) : 0<degreeOrderScale n := Nat.two_pow_pos _

theorem order_scale_grows : Tendsto degreeOrderScale atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [log_two_tendsto.eventually_ge_atTop (8*a)] with n size
  exact (Nat.lt_two_pow_self (n:=a)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem order_scale_range {n : ℕ} (np : 0<n) :
    (degreeOrderScale n)^8≤n ∧ n<256*(degreeOrderScale n)^8 := by
  let h := Nat.log 2 n
  have eq : (degreeOrderScale n)^8=2^((h/8)*8) := (pow_mul 2 (h/8) 8).symm
  rw [eq]
  constructor
  · exact (Nat.pow_le_pow_right (by decide) (by omega : h/8*8≤h)).trans (Nat.pow_log_le_self 2 np.ne')
  · have bound : h+1≤8+h/8*8 := by omega
    have cap := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le (Nat.pow_le_pow_right (by decide) bound)
    simpa [pow_add] using cap

theorem degree_order_loss {u c : ℕ} (up : 0<u) (bound : c≤256*u^2) :
    (2*u+2)*c+2*u*c^2≤140000*u^7 := by
  have a : (2*u+2)*c≤(4*u)*(256*u^2) := Nat.mul_le_mul (by omega) bound
  have b := Nat.mul_le_mul_left (2*u) (Nat.pow_le_pow_left bound 2)
  have low : u^3≤u^7 := Nat.pow_le_pow_right up (by decide)
  have high : u^5≤u^7 := Nat.pow_le_pow_right up (by decide)
  nlinarith only [a,b,low,high]

theorem order_scale_mono : Monotone degreeOrderScale := by
  intro a b le
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.log_mono_right le))

theorem order_scale_half_compare {n m : ℕ} (mp : 0 < m) (low : n/2 ≤ m) :
    degreeOrderScale n≤2*degreeOrderScale m := by
  let a := Nat.log 2 n/8
  let b := Nat.log 2 m/8
  have ab : a≤b+1 := by
    by_contra! bad
    have height : (4*degreeOrderScale m)^8≤(degreeOrderScale n)^8 := by
      apply Nat.pow_le_pow_left _ 8
      change 4*2^b≤2^a
      rw [show 4*2^b=(2:ℕ)^(2+b) by rw [pow_add];rfl]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have np : 0<n := by
      by_contra! zero
      have z : n=0 := by omega
      simp [a,z] at bad
    have nr := (order_scale_range np).1
    have mr := (order_scale_range mp).2
    have small : n≤2*m+1 := by omega
    have pos := Nat.pow_pos (order_scale_pos m) (n:=8)
    nlinarith only [height,nr,mr,small,pos]
  change 2^a≤2*2^b
  exact (Nat.pow_le_pow_right (by decide) ab).trans_eq (by rw [pow_succ,Nat.mul_comm])

#print axioms order_scale_range
#print axioms degree_order_loss
#print axioms order_scale_half_compare
end CunninghamChain.JonesFactorCounting
