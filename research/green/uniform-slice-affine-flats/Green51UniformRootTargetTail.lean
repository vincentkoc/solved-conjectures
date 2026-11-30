import Green51SliceFlatParameters
import Green51SliceChartTransport
import Green51RowTailTransfer

/-! # The probability that a single affine flat is covered at square-root size -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise
local notation "F" => ZMod 2

set_option maxHeartbeats 850000 in
theorem marked_flat_tail {n m : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n)
    {U : Finset (Cube n)} (target : U∈Green51SidonThinning.targets (slice_cut n) univ) :
    (2:ℝ)^(n*(slice_cut n+3+slice_cut n/8)+m+3)*code_share (hitting_codes (0:Cube m) U) ≤ 3 := by
  classical
  let k := slice_cut n
  let r := 8*(k+1)
  let P := r^3+1
  let t := 2^k-P
  let h := m/2
  let g := n*(k+3+k/8)+m+3
  obtain ⟨far,small,steps,fill,entropy⟩ := slice_parameters n m large span lower
  change k+2<n at far
  change 2*(k+1)+1+h ≤ m at small
  change g+n ≤ h*r at steps
  change P+t=2^k at fill
  change 16*(g+k*P) ≤ t at entropy
  obtain ⟨H,inside,ub⟩ := target_span target
  obtain ⟨K,e,add,card⟩ := complementary_chart H
  have embed (z : H) : e (0,z)=(z:Cube n) := by simp [add]
  change Fintype.card H ≤ 2^(k+1) at ub
  obtain ⟨j,four⟩ := four_blocks H K card ub far
  let T := target_letters H U
  have size : U.card=2^k := (Green51SidonThinning.target_inside target).1
  obtain ⟨maxi,mini⟩ := target_letter_count H U inside
  change T.card ≤ U.card at maxi
  change U.card ≤ T.card+1 at mini
  have top := maxi.trans_eq size
  have room : r*r^2+t ≤ T.card := by dsimp [P] at fill; nlinarith only [fill,mini,size]
  have enough : t ≤ T.card := by omega
  have cube : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  have cap : Fintype.card K*Fintype.card H ≤ 2*Fintype.card (Cube m)^2 := by
    rw [card,cube,←pow_mul,Nat.mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have oc := cell_occupancy (I:=↥K) (0:Cube m) T r t j room four cap
  rw [cube,Nat.cast_pow,Nat.cast_ofNat] at oc
  let q : ℝ := Fintype.card K
  let s : ℝ := Fintype.card H
  have qp : 0 ≤ q := Nat.cast_nonneg _
  have sp : 0 ≤ s := Nat.cast_nonneg _
  have qs : q ≤ (2:ℝ)^n := by
    have hn := (Nat.le_mul_of_pos_right (Fintype.card K) (Fintype.card_pos (α:=↥H))).trans_eq card
    dsimp only [q]; exact_mod_cast hn
  have qsprod : q*s ≤ 2*((2:ℝ)^m)^2 := by rw [cube] at cap; dsimp only [q,s]; exact_mod_cast cap
  have hs : s ≤ (2:ℝ)^(k+1) := by dsimp only [s]; exact_mod_cast ub
  obtain ⟨a,b⟩ := cell_power_bounds sp qp qsprod qs hs small steps
  have c := coupon_term fill enough top entropy
  have bd := mul_le_mul_of_nonneg_left ((chart_probability (0:Cube m) U K H e embed).trans oc)
    (show 0 ≤ (2:ℝ)^g by positivity)
  change (2:ℝ)^g*code_share (hitting_codes (0:Cube m) U) ≤ 3
  change _ ≤ (2:ℝ)^g*(q*(s/2^m)^r+(q*(s/2^m)^3)^r+(T.card.choose t:ℝ)*(15/16:ℝ)^t) at bd
  rw [mul_add,mul_add] at bd
  linarith only [a,b,c,bd]

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.marked_flat_tail
