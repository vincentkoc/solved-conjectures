import Mathlib

/-! # The binomial slice at an integral mean has mass at least one over the number of slices -/

open Finset

namespace Green39ModalSliceMass

def mass (N : ℕ) (p q : ℝ) (j : ℕ) : ℝ := N.choose j*(p^j*q^(N-j))

private theorem step {N j : ℕ} (jN : j<N) (p q : ℝ) :
    mass N p q (j+1)*((j+1:ℝ)*q) = mass N p q j*(((N:ℝ)-j)*p) := by
  have count : (N.choose (j+1):ℝ)*(j+1)=(N.choose j:ℝ)*((N:ℝ)-j) := by
    have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq N j)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub jN.le] using e
  unfold mass
  rw [show N-j=N-(j+1)+1 by omega,pow_succ p,pow_succ q]
  linear_combination (p^j*q^(N-(j+1))*p*q)*count

private theorem chain {f : ℕ → ℝ} {i h : ℕ} (fit : i ≤ h)
    (steps : ∀ j, i ≤ j → j<h → f j ≤ f (j+1)) : f i ≤ f h := by
  induction h,fit using Nat.le_induction with
  | base => exact le_rfl
  | succ h ih hprev =>
    exact (hprev (fun j lo hi => steps j lo (by omega))).trans (steps h ih (by omega))

theorem largest {N k j : ℕ} {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1)
    (mean : (N:ℝ)*p=k) (fit : k ≤ N) (jN : j ≤ N) : mass N p q j ≤ mass N p q k := by
  have move (i : ℕ) (hi : i<N) := step hi p q
  have pos (i : ℕ) : 0 ≤ mass N p q i := by unfold mass;positivity
  by_cases left : j ≤ k
  · apply chain left
    intro i lo hi
    have ir : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    have gain : ((i:ℝ)+1)*q  ≤  ((N:ℝ)-i)*p := by nlinarith only [ir,mean,norm,pp,mul_nonneg pp.le (by norm_num : (0:ℝ) ≤ 1),congrArg (fun z : ℝ => (i:ℝ)*z) norm]
    apply le_of_mul_le_mul_right _ (show 0<((i:ℝ)+1)*q by positivity)
    rw [move i (hi.trans_le fit)]
    exact mul_le_mul_of_nonneg_left gain (pos i)
  · have chain' : -mass N p q k  ≤  -mass N p q j := by
      apply chain (f:=fun i => -mass N p q i) (by omega : k ≤ j)
      intro i lo hi
      have ir : (k:ℝ) ≤ i := by exact_mod_cast lo
      have loss : ((N:ℝ)-i)*p  ≤  ((i:ℝ)+1)*q := by nlinarith only [ir,mean,qp,congrArg (fun z : ℝ => (i:ℝ)*z) norm]
      apply neg_le_neg
      apply le_of_mul_le_mul_right _ (show 0<((i:ℝ)+1)*q by positivity)
      rw [move i (hi.trans_le jN)]
      exact mul_le_mul_of_nonneg_left loss (pos i)
    linarith only [chain']

theorem peak {N k : ℕ} {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1)
    (mean : (N:ℝ)*p=k) (fit : k ≤ N) : 1  ≤  ((N:ℝ)+1)*mass N p q k := by
  have sum : (∑ j∈range (N+1), mass N p q j)=1 := by
    calc
      _ = (p+q)^N := by
        rw [add_pow]
        apply sum_congr rfl
        intro i _
        unfold mass
        ring
      _ = 1 := by rw [norm,one_pow]
  calc
    1 = _ := sum.symm
    _  ≤  ∑ _j∈range (N+1), mass N p q k := sum_le_sum fun j hj => largest pp qp norm mean fit (by have := mem_range.mp hj;omega)
    _ = _ := by simp

#print axioms largest
#print axioms peak

end Green39ModalSliceMass
