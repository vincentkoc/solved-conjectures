import Green39CouponSliceLaw
import Green39QuotientAtomPartition

/-! # The two-point law for the optimal terminal cost at the first quotient transition -/

open Finset Filter Topology Real Green39QuotientCouponScales Green39QuotientCouponRates Green39CouponSliceLaw
open Green39IndependentSliceProbability Green39IsolatedQuotientOrders Green39QuotientAtomTails
open Green39TerminalStationaryMinimum Green39QuotientAtomPartition
open scoped Classical Pointwise

namespace Green39TerminalTwoPointLaw

noncomputable def atom (q d k i : ℕ) : ℝ :=
  if ok : 0 < q ∧ 0 < d then
    letI : NeZero (q*d) := ⟨(Nat.mul_pos ok.1 ok.2).ne'⟩
    chance (fun A : Finset (ZMod (q*d)) => terminal k A=i*d) k
  else 0

noncomputable def tail (q d k : ℕ) : ℝ :=
  if ok : 0 < q ∧ 0 < d then
    letI : NeZero (q*d) := ⟨(Nat.mul_pos ok.1 ok.2).ne'⟩
    chance (fun A : Finset (ZMod (q*d)) => 2*d < terminal k A) k
  else 0

theorem bounds {q d k : ℕ} (two : 2 ≤ q) (kp : 0 < k) (fits : k ≤ d) (gap : isolated (q*d) k d 2) :
    atom q d k 1=first q d k ∧ 0 ≤ tail q d k ∧ tail q d k ≤ (q:ℝ)*exp (-(2*(k:ℝ)/q)) ∧
      atom q d k 1+atom q d k 2+tail q d k=1 := by
  have qp : 0 < q := by omega
  have dp : 0 < d := kp.trans_le fits
  let : NeZero q := ⟨qp.ne'⟩
  let : NeZero (q*d) := ⟨(Nat.mul_pos qp dp).ne'⟩
  simp only [atom,first,tail,qp,dp,and_self,dif_pos,one_mul]
  refine ⟨first_probability kp dp fits gap,?_,upper_tail two dp fits,sum_one kp dp fits gap⟩
  unfold chance
  positivity

theorem law {q d k : ℕ → ℕ} {c : ℝ} (W : Window q d k c)
    (isol : ∀ᶠ j in atTop,2 ≤ q j ∧ 0 < k j ∧ k j ≤ d j ∧ isolated (q j*d j) (k j) (d j) 2) :
    Tendsto (fun j => atom (q j) (d j) (k j) 1) atTop (𝓝 (exp (-exp (-c)))) ∧
    Tendsto (fun j => atom (q j) (d j) (k j) 2) atTop (𝓝 (1-exp (-exp (-c)))) ∧
    Tendsto (fun j => tail (q j) (d j) (k j)) atTop (𝓝 0) := by
  have finite := isol.mono fun j h => bounds h.1 h.2.1 h.2.2.1 h.2.2.2
  have fit := isol.mono fun j h => h.2.2.1.trans (by
    simpa only [one_mul] using Nat.mul_le_mul_right (d j) (show 1 ≤ q j by omega))
  have firstlim := (Green39CouponSliceLaw.limit W fit).congr' (finite.mono fun _ h => h.1.symm)
  have zero := squeeze_zero' (finite.mono fun _ h => h.2.1) (finite.mono fun _ h => h.2.2.1) (two_miss W)
  have second := ((tendsto_const_nhds (x:=(1:ℝ))).sub firstlim).sub zero
  simp only [sub_zero] at second
  exact ⟨firstlim,second.congr' (finite.mono fun _ h => by linarith only [h.2.2.2]),zero⟩

#print axioms bounds
#print axioms law

end Green39TerminalTwoPointLaw
