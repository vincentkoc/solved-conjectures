import Erdos478RisingRatioCrossing

/-! # Two unequal-stride rising products can balance at only one positive length -/
namespace Erdos478.RisingOverlaps
open Finset

def balance (a b : ℕ) (x y : ℚ) (n : ℕ) := rise x (n*a)/rise y (n*b)

theorem balance_succ (a b n : ℕ) (x y : ℚ) :
    balance a b x y (n+1)=balance a b x y n*ratio a b x y n := by
  simp only [balance,ratio,Nat.add_mul,one_mul,rise_add,Nat.cast_mul,mul_div_mul_comm]

theorem total_ratio (a b n : ℕ) (x y : ℚ) : ∏ j∈range n,ratio a b x y j=balance a b x y n := by
  induction n with
  | zero => simp [balance,rise]
  | succ n ih => rw [prod_range_succ,ih,balance_succ]

theorem after_balance {x y : ℚ} (hx : 0<x) (hy : 0<y) {a b : ℕ} (hb : 0<b) (ba : b<a)
    {m n : ℕ} (hm : 0<m) (mn : m<n) (eq : rise x (m*a)=rise y (m*b)) :
    rise y (n*b)<rise x (n*a) := by
  have balanced : balance a b x y m=1 := by
    rw [balance,eq,div_self (rise_pos hy _).ne']
  have hit : ∃ i<m,1≤ratio a b x y i := by
    by_contra! below
    have low := prod_lt_prod_of_nonempty (s:=range m) (g:=fun _ => (1:ℚ)) (fun _ _ => ratio_pos hx hy)
      (fun i hi => below i (mem_range.mp hi)) ⟨0,mem_range.mpr hm⟩
    simp only [prod_const_one,total_ratio,balanced,lt_self_iff_false] at low
  obtain ⟨i,im,h⟩ := hit
  have grow (j : ℕ) (mj : m≤j) : balance a b x y j<balance a b x y (j+1) := by
    rw [balance_succ]
    exact lt_mul_of_one_lt_right (div_pos (rise_pos hx _) (rise_pos hy _)) (later_above hb ba hx hy (im.trans_le mj) h)
  have above : 1<balance a b x y n := by
    induction n,mn using Nat.le_induction with
    | base => exact balanced ▸ grow m le_rfl
    | succ j h' ih => exact ih.trans (grow j (by omega))
  exact (one_lt_div (rise_pos hy _)).mp above

#print axioms after_balance
end Erdos478.RisingOverlaps
